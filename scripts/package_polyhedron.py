#!/usr/bin/env python3
"""Build a deterministic source archive for the standalone math study."""
import argparse
import binascii
import gzip
import hashlib
import io
from pathlib import Path
import struct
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

def stored_gzip(data):
    """RFC 1952 envelope with byte-aligned, fixed-size stored DEFLATE blocks.

    Compression library versions may produce different valid compressed bytes.
    A source study is small enough to prefer completely specified bytes.
    """
    result = bytearray(b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\xff")
    for start in range(0, max(1, len(data)), 65535):
        block = data[start:start + 65535]
        result.append(1 if start + len(block) == len(data) else 0)
        result.extend(struct.pack("<HH", len(block), len(block) ^ 0xffff))
        result.extend(block)
    result.extend(struct.pack("<II", binascii.crc32(data) & 0xffffffff, len(data) & 0xffffffff))
    return bytes(result)

def build(root):
    entries = {name: (root / name).read_bytes() for name in FILES}
    entries["Package.swift"] = MANIFEST.encode()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in sorted(entries.items()):
            info = tarfile.TarInfo(name)
            info.size = len(data)
            info.mode = 0o644
            info.mtime = info.uid = info.gid = 0
            tar.addfile(info, io.BytesIO(data))
    raw = buf.getvalue()
    result = stored_gzip(raw)
    assert gzip.decompress(result) == raw
    return result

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
