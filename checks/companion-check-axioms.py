"""Compare each requested Lean axiom print with the captured kernel output."""
from collections import Counter
from pathlib import Path
import re
import sys

source, log = [Path(arg).read_text(encoding="utf-8-sig") for arg in sys.argv[1:]]
requested = re.findall(r"^#print axioms (\S+)\s*$", source, re.MULTILINE)
reported = re.findall(r"'([^'\s]+)' depends on axioms:\s*\[([^\]]*)\]", log)
if len(requested) != len(set(requested)):
    raise ValueError("Duplicate #print directive in source")
if Counter(requested) != Counter(name for name, _ in reported):
    raise ValueError(f"Missing or duplicated reports: {Counter(requested) - Counter(n for n, _ in reported)}; "
                     f"unexpected reports: {Counter(n for n, _ in reported) - Counter(requested)}")
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, values in reported:
    axioms = [part.strip() for part in values.split(",")]
    if set(axioms) != standard or len(axioms) != len(standard):
        raise ValueError(f"{name} has a different axiom list: {axioms}")
    print(f"{name}: {', '.join(axioms)}")
print(f"{len(requested)} requested declarations, {len(reported)} reports; "
      "all depend precisely on propext, Classical.choice, Quot.sound; no sorryAx or other axioms")
