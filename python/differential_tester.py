#!/usr/bin/env python3
"""
differential_tester.py

Automated differential testing harness validating Axiom solver correctness,
soundness, and model consistency against the SMT-LIB 2.6 standard and Z3.
"""

import argparse
import sys
import subprocess
import shutil
import tempfile
import time
from pathlib import Path
from typing import Optional, Tuple
from smtlib_generator import SMTLIBGenerator


DEFAULT_AXIOM_BIN = str(Path(__file__).resolve().parents[1] / ".build/debug/axiom")


def solver_status(result):
    """Read one successful SMT-LIB check-sat response, not a diagnostic substring."""
    if result.returncode != 0:
        return None
    lines = [line.strip() for line in result.stdout.splitlines() if line.strip()]
    answers = [line for line in lines if line != "success"]
    # This harness submits exactly one check-sat and requests no model/stats.
    # Extra diagnostic or malformed output cannot establish a solver decision.
    return answers[0] if len(answers) == 1 and answers[0] in {"sat", "unsat", "unknown"} else None


class DifferentialTester:
    """Orchestrates cross-solver differential testing and fuzzing."""

    def __init__(self, axiom_bin: str = DEFAULT_AXIOM_BIN, z3_bin: Optional[str] = None, *, seed: int = 2026):
        self.axiom_bin = axiom_bin
        self.z3_bin = z3_bin or shutil.which("z3")
        self.generator = SMTLIBGenerator(seed=seed)

    def run_axiom(self, script_path: str) -> Tuple[Optional[str], float]:
        """Executes Axiom solver on an SMT-LIB script."""
        start = time.perf_counter()
        try:
            res = subprocess.run(
                [self.axiom_bin, script_path],
                capture_output=True,
                text=True,
                timeout=10.0
            )
            elapsed = (time.perf_counter() - start) * 1000.0
            return solver_status(res), elapsed
        except subprocess.TimeoutExpired:
            return "timeout", 10000.0
        except Exception as e:
            return f"error: {e}", 0.0

    def run_z3(self, script_path: str) -> Tuple[Optional[str], float]:
        """Executes Z3 reference solver on an SMT-LIB script."""
        if not self.z3_bin:
            return None, 0.0
        start = time.perf_counter()
        try:
            res = subprocess.run(
                [self.z3_bin, script_path],
                capture_output=True,
                text=True,
                timeout=10.0
            )
            elapsed = (time.perf_counter() - start) * 1000.0
            return solver_status(res), elapsed
        except subprocess.TimeoutExpired:
            return "timeout", 10000.0
        except Exception:
            return None, 0.0

    def test_theory(self, theory: str, iterations: int = 15) -> bool:
        """Runs differential fuzzing across a specific theory domain."""
        if iterations < 1:
            raise ValueError("iterations must be positive")
        print(f"\n[*] Differential Testing Domain: {theory.upper()} ({iterations} iterations)")
        if not self.z3_bin:
            print("  [!] Z3 is required for differential testing; no comparison was performed.")
            return False
        all_passed = True

        for i in range(1, iterations + 1):
            if theory == "qf_lra":
                script = self.generator.generate_qf_lra(num_vars=4, num_constraints=6)
            elif theory == "qf_lia":
                script = self.generator.generate_qf_lia(num_vars=4, num_constraints=6)
            elif theory == "qf_bv":
                script = self.generator.generate_qf_bv(bitwidth=8, num_vars=3, num_ops=4)
            elif theory == "euf":
                script = self.generator.generate_euf(num_funcs=2, num_constants=4, num_equalities=5)
            else:
                raise ValueError(f"Unknown theory domain: {theory}")

            with tempfile.TemporaryDirectory(prefix="axiom-differential-") as directory:
                script_path = Path(directory) / "input.smt2"
                script_path.write_text(script, encoding="utf-8")
                axiom_res, axiom_ms = self.run_axiom(str(script_path))
                z3_res, z3_ms = self.run_z3(str(script_path))

            status = "PASS"
            if axiom_res not in {"sat", "unsat"} or z3_res not in {"sat", "unsat"}:
                all_passed = False
                print(f"  [!] INCONCLUSIVE on iteration {i}: Axiom={axiom_res}, Z3={z3_res}")
            elif z3_res != axiom_res:
                status = "MISMATCH"
                all_passed = False
                print(f"  [!] MISMATCH on iteration {i}: Axiom={axiom_res} ({axiom_ms:.2f}ms), Z3={z3_res} ({z3_ms:.2f}ms)")
            else:
                comp_str = f", Z3={z3_res} ({z3_ms:.2f}ms)"
                print(f"  [+] Case {i:02d}: Axiom={axiom_res} ({axiom_ms:.2f}ms){comp_str} -> {status}")

        return all_passed


def main(argv=None):
    parser = argparse.ArgumentParser(description="Compare Axiom and Z3 for reproducible fixtures.")
    parser.add_argument("--iterations", type=int, default=5, help="cases per theory (default: 5)")
    parser.add_argument("--seed", type=int, default=2026, help="fixture seed (default: 2026)")
    args = parser.parse_args(argv)
    if args.iterations < 1:
        parser.error("--iterations must be positive")
    tester = DifferentialTester(seed=args.seed)
    theories = ["qf_lra", "qf_lia", "qf_bv", "euf"]
    success = True
    for t in theories:
        passed = tester.test_theory(t, iterations=args.iterations)
        if not passed:
            success = False

    if success:
        print("\n[SUCCESS] Differential testing passed with zero discrepancies across all theories.")
        return 0
    else:
        print("\n[FAILURE] Differential discrepancies detected.")
        return 1


if __name__ == "__main__":
    sys.exit(main())
