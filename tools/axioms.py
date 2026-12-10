#!/usr/bin/env python3
"""Print the axioms of every theorem and lemma in LaplacianGrowth/**/*.lean of the current checkout, and fail unless each
depends only on propext, Classical.choice and Quot.sound. Names are qualified by the enclosing `namespace` lines."""
import os, pathlib, re, subprocess, sys
D = pathlib.Path.cwd()
names, mods = [], []
for f in sorted((D / "LaplacianGrowth").rglob("*.lean")):
    stack, found = [], []
    for line in f.read_text().splitlines():
        m = re.match(r"namespace (\S+)", line)
        if m: stack.append(m.group(1)); continue
        m = re.match(r"end (\S+)", line)
        if m and stack and stack[-1] == m.group(1): stack.pop(); continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:protected\s+|private\s+)?(?:theorem|lemma) (\S+)", line)
        if m:
            n = m.group(1)
            found.append(n[len("_root_."):] if n.startswith("_root_.") else ".".join(stack + [n]))
    if found: names += found; mods.append(".".join(f.relative_to(D).with_suffix("").parts))
if not names: print("axioms: NOTHING CHECKED"); sys.exit(2)
src = "".join(f"import {m}\n" for m in mods) + "".join(f"#print axioms {n}\n" for n in names)
tmp = D / ".lake" / "AxiomsCheck.lean"; tmp.write_text(src)
# `CXB` is an optional build wrapper used on the authors' build machine (a command `$CXB <tree> env lean <file>` that
# runs Lean under a memory cap and prints `log: <path>`; the `GATE_*` and `CXB_*` variables are its settings). Unset,
# the script runs plain `lake env lean`.
env = dict(os.environ, CXB_SLOTS=os.environ.get("GATE_SLOTS", "25 26"), CXB_RESV=os.environ.get("GATE_RESV", "12"),
           CXB_MEM=os.environ.get("GATE_MEM", "24"), CXB_THR="4")
cmd = [os.environ["CXB"], str(D), "env", "lean", str(tmp)] if os.environ.get("CXB") else ["lake", "env", "lean", str(tmp)]
res = subprocess.run(cmd, cwd=D, capture_output=True, text=True, env=env)
m = re.search(r"log: (\S+)", res.stdout + res.stderr)
out = pathlib.Path(m.group(1)).read_text() if m and pathlib.Path(m.group(1)).exists() else res.stdout + res.stderr
ok = {"propext", "Classical.choice", "Quot.sound"}
seen, bad = 0, []
for m in re.finditer(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
    seen += 1
    ax = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    if ax - ok: bad.append(f"{m.group(1)}: {sorted(ax - ok)}")
if seen != len(names): print(f"axioms: expected {len(names)} reports, got {seen}\n{out[-1500:]}"); sys.exit(1)
nb = sum(1 for n in names if ".Book." in n)
if nb == 0: print("axioms: NO Book THEOREM CHECKED"); sys.exit(2)
print("axioms: BAD " + "; ".join(bad) if bad else f"axioms: OK ({seen} theorems, {nb} Book)"); sys.exit(1 if bad else 0)
