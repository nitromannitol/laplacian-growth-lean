#!/usr/bin/env python3
"""Fail (exit 1) if Lean code under the given directory uses a forbidden token outside comments and strings."""
import pathlib, re, sys
BAD = [r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"^\s*(private\s+|protected\s+|noncomputable\s+)*axiom\b",
       r"\bunsafe\b", r"\bimplemented_by\b", r"@\[extern", r"\bdecide\s*:=\s*true\b"]
def strip(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i): depth += 1; i += 2; continue
        if depth and src.startswith("-/", i): depth -= 1; i += 2; continue
        if depth: out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"': j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)
hits, files = [], 0
for f in sorted(pathlib.Path(sys.argv[1]).rglob("*.lean")):
    files += 1
    code = strip(f.read_text())
    for k, line in enumerate(code.splitlines(), 1):
        for pat in BAD:
            if re.search(pat, line): hits.append(f"{f}:{k}: {line.strip()[:100]}")
        m = re.search(r"maxHeartbeats\s+(\d+)", line)
        if m and int(m.group(1)) > 400000: hits.append(f"{f}:{k}: maxHeartbeats {m.group(1)}")
if files == 0: print("forbidden: NOTHING CHECKED"); sys.exit(2)
print("\n".join(hits) if hits else f"forbidden: OK ({files} files)"); sys.exit(1 if hits else 0)
