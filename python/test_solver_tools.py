"""Regression checks for generated SMT-LIB and differential result handling."""
import contextlib
import io
import shutil
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from benchmark_runner import run_benchmark
from differential_tester import DifferentialTester, solver_status
from smtlib_generator import SMTLIBGenerator


class SolverToolsTests(unittest.TestCase):
    def test_differential_cli_uses_requested_iterations_and_seed(self):
        from differential_tester import main

        with patch("differential_tester.DifferentialTester") as factory, \
                contextlib.redirect_stdout(io.StringIO()):
            factory.return_value.test_theory.return_value = True
            self.assertEqual(main(["--iterations", "3", "--seed", "42"]), 0)
        factory.assert_called_once_with(seed=42)
        cases = factory.return_value.test_theory.call_args_list
        self.assertEqual([call.args[0] for call in cases], ["qf_lra", "qf_lia", "qf_bv", "euf"])
        self.assertTrue(all(call.kwargs["iterations"] == 3 for call in cases))

    def test_differential_cli_rejects_empty_runs_before_starting_solvers(self):
        from differential_tester import main

        with patch("differential_tester.DifferentialTester") as factory, \
                contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            main(["--iterations", "0"])
        self.assertEqual(error.exception.code, 2)
        factory.assert_not_called()

    def test_default_solver_resolves_relative_to_the_checkout(self):
        wanted = str(Path(__file__).resolve().parents[1] / ".build/debug/axiom")
        self.assertEqual(DifferentialTester(z3_bin="local-fixture").axiom_bin, wanted)
        results = [subprocess.CompletedProcess([], 0, status + "\n", "")
                   for status in ("unsat", "sat", "unsat", "unsat")]
        with patch("benchmark_runner.subprocess.run", side_effect=results) as spawn:
            self.assertTrue(run_benchmark())
        self.assertTrue(all(call.args[0][0] == wanted for call in spawn.call_args_list))

    def test_explicit_solver_paths_are_not_rebased(self):
        explicit = "./test-bin/axiom"
        self.assertEqual(DifferentialTester(axiom_bin=explicit).axiom_bin, explicit)
        results = [subprocess.CompletedProcess([], 0, status + "\n", "")
                   for status in ("unsat", "sat", "unsat", "unsat")]
        with patch("benchmark_runner.subprocess.run", side_effect=results) as spawn:
            self.assertTrue(run_benchmark(explicit))
        self.assertTrue(all(call.args[0][0] == explicit for call in spawn.call_args_list))

    def test_benchmark_reports_invalid_solver_output_without_crashing(self):
        with tempfile.TemporaryDirectory() as folder:
            solver = Path(folder) / "solver"
            solver.write_text("#!/bin/sh\nprintf '\\377'\n", encoding="utf-8")
            solver.chmod(0o700)
            report = io.StringIO()
            with contextlib.redirect_stdout(report):
                self.assertFalse(run_benchmark(str(solver)))
        self.assertEqual(report.getvalue().count("(FAIL)"), 4)

    def test_single_successful_status(self):
        for status in ("sat", "unsat", "unknown"):
            with self.subTest(status=status):
                result = subprocess.CompletedProcess([], 0, status + "\n", "")
                self.assertEqual(solver_status(result), status)

    def test_diagnostics_and_failed_processes_are_not_decisions(self):
        for output, code in (("saturation statistics", 0), ("sat", 1),
                             ("sat\nunsat", 0), ("", 0)):
            with self.subTest(output=output, code=code):
                self.assertIsNone(solver_status(subprocess.CompletedProcess([], code, output, "")))

    def test_non_protocol_output_cannot_be_counted_as_a_decision(self):
        for output in ("SAT\n", "sat\nnot a valid response\n",
                       "sat\n(error\n\"bad\")\n",
                       "solver crashed\nunsat\n"):
            with self.subTest(output=output):
                self.assertIsNone(solver_status(subprocess.CompletedProcess([], 0, output, "")))
        self.assertEqual(solver_status(subprocess.CompletedProcess([], 0, "\n success \n sat \n", "")), "sat")

    def test_error_response_invalidates_otherwise_successful_status(self):
        for output in ('(error "command unsupported")\nsat\n', 'sat\n(error "command unsupported")\n'):
            with self.subTest(output=output):
                self.assertIsNone(solver_status(subprocess.CompletedProcess([], 0, output, "")))
        self.assertEqual(solver_status(subprocess.CompletedProcess([], 0, "success\nsat\n", "")), "sat")

    def test_absent_reference_cannot_pass_differential_testing(self):
        with patch("differential_tester.shutil.which", return_value=None):
            tester = DifferentialTester(axiom_bin="/missing/axiom")
        self.assertFalse(tester.test_theory("qf_lra", iterations=1))

    def test_empty_differential_run_cannot_pass(self):
        tester = DifferentialTester(z3_bin="fixture-z3")
        for iterations in (0, -1):
            with self.subTest(iterations=iterations):
                with self.assertRaisesRegex(ValueError, "iterations must be positive"):
                    tester.test_theory("qf_lra", iterations=iterations)

    def test_generated_inputs_are_removed_after_both_solvers_finish(self):
        tester = DifferentialTester(z3_bin="fixture-z3")
        paths = []

        def solve(path):
            source = Path(path)
            self.assertTrue(source.is_file())
            self.assertIn("(check-sat)", source.read_text(encoding="utf-8"))
            paths.append(source)
            return "sat", 1.0

        with patch.object(tester, "run_axiom", side_effect=solve), \
                patch.object(tester, "run_z3", side_effect=solve):
            self.assertTrue(tester.test_theory("qf_lra", iterations=2))
        self.assertEqual(len(set(paths)), 2)
        self.assertTrue(all(not path.exists() and not path.parent.exists() for path in paths))

    def test_generated_input_is_removed_if_solver_raises(self):
        tester = DifferentialTester(z3_bin="fixture-z3")
        paths = []

        def fail(path):
            paths.append(Path(path))
            raise RuntimeError("solver fixture failed")

        with patch.object(tester, "run_axiom", side_effect=fail):
            with self.assertRaisesRegex(RuntimeError, "solver fixture failed"):
                tester.test_theory("qf_lra", iterations=1)
        self.assertTrue(all(not path.exists() and not path.parent.exists() for path in paths))

    def test_generated_linear_terms_use_standard_unary_negation(self):
        for method, suffix in (("generate_qf_lia", ""), ("generate_qf_lra", r"\.0")):
            with self.subTest(method=method):
                output = getattr(SMTLIBGenerator(seed=2026), method)(num_constraints=30)
                self.assertNotRegex(output, r"(?<![\w])-[0-9]+")
                self.assertRegex(output, r"\(\* \(- [0-9]+" + suffix + r"\)")
                self.assertRegex(output, r" \(- [0-9]+" + suffix + r"\)\)\)")

    def test_single_variable_linear_problems_can_be_generated(self):
        for method, sort in (("generate_qf_lia", "Int"), ("generate_qf_lra", "Real")):
            with self.subTest(method=method):
                generate = getattr(SMTLIBGenerator(seed=17), method)
                source = generate(num_vars=1, num_constraints=6)
                self.assertEqual(source.count("(declare-const "), 1)
                self.assertIn(f" {sort})", source)
                self.assertIn("(assert ", source)
                self.assertIn("(check-sat)", source)
                with self.assertRaisesRegex(ValueError, "num_vars must be positive"):
                    generate(num_vars=0)

    @unittest.skipUnless(shutil.which("z3"), "Z3 executable is required")
    def test_generated_linear_outputs_are_accepted_by_z3(self):
        for seed in (0, 17, 2026):
            for method in ("generate_qf_lia", "generate_qf_lra"):
                with self.subTest(seed=seed, method=method):
                    source = getattr(SMTLIBGenerator(seed=seed), method)()
                    result = subprocess.run([shutil.which("z3"), "-in"], input=source,
                                            text=True, capture_output=True, timeout=10)
                    self.assertIn(solver_status(result), {"sat", "unsat"},
                                  result.stdout + result.stderr)

    def test_other_generator_dimensions_are_validated_before_rng_use(self):
        generator = SMTLIBGenerator(seed=19)
        before = generator.rng.getstate()
        for method in (generator.generate_qf_lia, generator.generate_qf_lra):
            for field, value in (("num_vars", True), ("num_vars", 2.5),
                                 ("num_constraints", -1), ("num_constraints", True)):
                with self.subTest(method=method.__name__, field=field, value=value):
                    with self.assertRaisesRegex(ValueError, field):
                        method(**{field: value})
                    self.assertEqual(generator.rng.getstate(), before)
            self.assertNotIn("(assert ", method(num_vars=1, num_constraints=0))
        for field, value in (("num_funcs", 0), ("num_funcs", True),
                             ("num_constants", 0), ("num_constants", 1.5),
                             ("num_equalities", -1), ("num_equalities", True)):
            with self.subTest(field=field, value=value):
                with self.assertRaisesRegex(ValueError, field):
                    generator.generate_euf(**{field: value})
                self.assertEqual(generator.rng.getstate(), before)
        self.assertNotIn("(assert ", generator.generate_euf(num_funcs=1, num_constants=1, num_equalities=0))

    def test_bitvector_dimensions_are_validated_before_rng_use(self):
        generator = SMTLIBGenerator(seed=19)
        before = generator.rng.getstate()
        for kwargs in ({"bitwidth": 0}, {"bitwidth": True}, {"bitwidth": 2.5},
                       {"num_vars": 0}, {"num_vars": True}, {"num_ops": -1},
                       {"num_ops": 0.5}):
            with self.subTest(kwargs=kwargs):
                with self.assertRaisesRegex(ValueError, "bitwidth|num_vars|num_ops"):
                    generator.generate_qf_bv(**kwargs)
                self.assertEqual(generator.rng.getstate(), before)

    def test_bitvector_generation_supports_one_variable_and_zero_operations(self):
        generator = SMTLIBGenerator(seed=7)
        source = generator.generate_qf_bv(bitwidth=1, num_vars=1, num_ops=4)
        self.assertEqual(source.count("(declare-const "), 1)
        self.assertEqual(source.count("(assert "), 4)
        self.assertIn("bv_0 bv_0", source)
        empty = generator.generate_qf_bv(bitwidth=1, num_vars=1, num_ops=0)
        self.assertNotIn("(assert ", empty)
        self.assertIn("(check-sat)", empty)

    @unittest.skipUnless(shutil.which("z3"), "Z3 executable is required")
    def test_generated_bitvector_widths_are_accepted_by_z3(self):
        for width in range(1, 34):
            with self.subTest(width=width):
                script = SMTLIBGenerator(seed=3).generate_qf_bv(bitwidth=width)
                result = subprocess.run([shutil.which("z3"), "-in"], input=script,
                                        text=True, capture_output=True, timeout=10)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(result.stdout.strip(), {"sat", "unsat", "unknown"})


if __name__ == "__main__":
    unittest.main()
