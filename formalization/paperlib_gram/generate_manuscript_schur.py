"""Regenerate a Lean proof module from the manuscript's pinned source files.

Usage: python generate_manuscript_schur.py --manifest manuscript_schur.json
       --source-root ../ridge_cca_v20 --output ManuscriptSchur.lean

Checksums use UTF-8 text with LF newlines, so the same manifest works on Windows or Unix.
Line numbers are one-based and inclusive. No Lean build artifacts or third-party Python
packages are used.
"""
import argparse
import hashlib
import json
from pathlib import Path


def generate(manifest, source_root):
    if manifest.get("format") != 1:
        raise ValueError("Unsupported manifest format")
    chunks = ["module", ""]
    chunks += ["public import " + name for name in manifest["imports"]]
    chunks += ["import all " + name for name in manifest.get("all_imports", [])]
    chunks += ["", "set_option maxHeartbeats 1800000", ""]
    for item in manifest["sources"]:
        path = (source_root / item["path"]).resolve()
        if not path.is_relative_to(source_root.resolve()):
            raise ValueError("Source path is outside the manuscript checkout")
        text = path.read_text(encoding="utf-8-sig")
        checksum = hashlib.sha256(text.encode("utf-8")).hexdigest()
        if checksum != item["sha256_lf"]:
            raise ValueError(f"{item['path']} differs from the source used for verification")
        lines = text.splitlines()
        body = []
        last = 0
        for first, end in item["ranges"]:
            if not last < first <= end <= len(lines):
                raise ValueError(f"Invalid line interval in {item['path']}")
            body.extend(lines[first-1:end])
            last = end
        code = "\n".join(body)
        for edit in item.get("compatibility_edits", []):
            if code.count(edit["before"]) != edit["occurrences"]:
                raise ValueError(f"Compatibility edit no longer matches {item['path']}")
            code = code.replace(edit["before"], edit["after"])
        chunks += ["-- From " + item["module"], "section", code]
        chunks += ["end"] * item["close_sections"]
        chunks += ["end", ""]
    return "\n".join(chunks) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    flags = parser.parse_args()
    manifest = json.loads(flags.manifest.read_text(encoding="utf8"))
    text = generate(manifest, flags.source_root)
    if hashlib.sha256(text.encode("utf-8")).hexdigest() != manifest["output_sha256_lf"]:
        raise ValueError("The generated Lean source differs from the verified source")
    flags.output.write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()
