"""Run the kernel axiom audit and compare every directive with its printed dependencies."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("logs", type=Path)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    package, logs = args.package.resolve(), args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    assert (package / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.35.0"
    build = package / ".lake/build"
    setup = json.loads((build / "ir/RidgeCCA.setup.json").read_text(encoding="utf-8-sig"))
    prefix = str(build / "lib/lean/RidgeCCA")
    setup["name"] = "Audit"
    setup["importArts"]["RidgeCCA"] = [
        [prefix + ".olean", prefix + ".olean.server"], [prefix + ".ir.sig", prefix + ".ir"]
    ]
    path = build / "native-audit.setup.json"
    path.write_text(json.dumps(setup, ensure_ascii=False), encoding="utf-8")
    log = logs / "native-axioms.log"
    with log.open("wb") as stream:
        subprocess.run([args.lake, "env", args.lean, "-DwarningAsError=true", f"--setup={path}",
                        "Audit.lean"], cwd=package, stdout=stream, stderr=subprocess.STDOUT, check=True)
    source = (package / "Audit.lean").read_text(encoding="utf-8-sig")
    expected = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
    output = log.read_text(encoding="utf-8-sig")
    pattern = r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    records = re.findall(pattern, output)
    if not expected or len(set(expected)) != len(expected) or (
        Counter(expected) != Counter(name for name, _ in records)
    ):
        raise ValueError("Axiom directives and printed declarations differ in name or multiplicity")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    groups = Counter()
    for name, axioms in records:
        actual = frozenset(a.strip() for a in axioms.split(",") if a.strip())
        if actual - allowed:
            raise ValueError(f"{name} uses unexpected axioms: {actual - allowed}")
        groups[", ".join(sorted(actual)) or "(none)"] += 1
    summary = [f"Distinct declarations requested and printed once: {len(expected)}",
               "Unexpected axioms: 0"]
    summary.extend(f"{names}: {count}" for names, count in sorted(groups.items()))
    (logs / "native-audit-summary.txt").write_text("\n".join(summary) + "\n", encoding="utf-8")
    print("\n".join(summary))


if __name__ == "__main__":
    main()
