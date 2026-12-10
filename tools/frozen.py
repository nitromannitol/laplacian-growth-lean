#!/usr/bin/env python3
"""Frozen book statements. `freeze` records the hash of every `def` or `abbrev` block (statements and the Book-level
definitions they use) in LaplacianGrowth/Book/Statements
that is not yet recorded; `check` fails if a recorded statement changed or disappeared. Records: tools/frozen.tsv."""
import hashlib, pathlib, re, sys
R = pathlib.Path(__file__).resolve().parent.parent
REC = R / "tools/frozen.tsv"
def blocks():
    out = {}
    for f in sorted((pathlib.Path.cwd() / "LaplacianGrowth/Book/Statements").glob("*.lean")):
        lines = f.read_text().splitlines()
        for i, line in enumerate(lines):
            m = re.match(r"(?:noncomputable )?(?:def|abbrev) (\S+)", line)
            if not m: continue
            j = i + 1
            while j < len(lines) and lines[j].strip() and not lines[j].startswith(("/--", "def ", "abbrev ", "noncomputable ", "end ")): j += 1
            text = "\n".join(l.rstrip() for l in lines[i:j])
            out[m.group(1)] = (hashlib.sha256(text.encode()).hexdigest()[:16], f.name)
    return out
def load():
    if not REC.exists(): return {}
    return {l.split("\t")[0]: l.split("\t")[1] for l in REC.read_text().splitlines() if l and not l.startswith("#")}
cur, rec = blocks(), load()
if sys.argv[1:] == ["freeze"]:
    new = {k: v for k, v in cur.items() if k not in rec}
    with REC.open("a") as h:
        for k, (sha, fn) in sorted(new.items()): h.write(f"{k}\t{sha}\t{fn}\n")
    print(f"frozen: {len(new)} new, {len(rec)} already recorded")
elif sys.argv[1:] == ["check"]:
    bad = [k for k, sha in rec.items() if k not in cur or cur[k][0] != sha]
    if not rec: print("frozen: NOTHING CHECKED"); sys.exit(2)
    print("frozen: CHANGED " + " ".join(bad) if bad else f"frozen: OK ({len(rec)} statements)"); sys.exit(1 if bad else 0)
