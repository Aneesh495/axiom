#!/usr/bin/env python3
"""Build a deterministic source archive for the standalone math study."""
import argparse
import gzip
import hashlib
import io
from pathlib import Path
import tarfile

FILES = (
    "Sources/AxiomCore/BigInt.swift",
    "Sources/AxiomCore/Rational.swift",
    "Sources/AxiomCore/PolyhedronStudy.swift",
    "Sources/AxiomCore/PolyhedronEnvelope.swift",
    "Sources/AxiomPolyhedronCLI/main.swift",
    "Sources/AxiomPolyhedronAcceptance/main.swift",
    "docs/polyhedral-study.md",
    "scripts/package_polyhedron.py",
    "scripts/test_polyhedral_cli.sh",
)
MANIFEST = "// swift-tools-version: 6.0\nimport PackageDescription\nlet package = Package(\n    name: \"AxiomPolyhedronStudy\",\n    platforms: [.macOS(.v14)],\n    products: [\n        .executable(name: \"axiom-polyhedron\", targets: [\"AxiomPolyhedronCLI\"]),\n        .executable(name: \"axiom-polyhedron-acceptance\", targets: [\"AxiomPolyhedronAcceptance\"])\n    ],\n    targets: [\n        .target(name: \"AxiomCore\"),\n        .executableTarget(name: \"AxiomPolyhedronCLI\", dependencies: [\"AxiomCore\"]),\n        .executableTarget(name: \"AxiomPolyhedronAcceptance\", dependencies: [\"AxiomCore\"])\n    ]\n)\n"

def build(root):
    entries = {name: (root / name).read_bytes() for name in FILES}
    entries["Package.swift"] = MANIFEST.encode()
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tar:
            for name, data in sorted(entries.items()):
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mode = 0o644
                info.mtime = info.uid = info.gid = 0
                tar.addfile(info, io.BytesIO(data))
    return buf.getvalue()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = build(Path(__file__).resolve().parents[1])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(data)
    print(f"source archive bytes={len(data)} sha256={hashlib.sha256(data).hexdigest()}")

if __name__ == "__main__":
    main()
