#!/usr/bin/env python3
"""Length of every declaration: `python3 -I tools/decl_length.py [--max 200] [paths...]` (default path LaplacianGrowth).

A declaration starts at the line (column 0) that holds its keyword (`theorem`, `lemma`, `def`, `abbrev`, `instance`,
`structure`, `inductive`, `class`, `opaque`, `example`), or at its attribute/modifier line just above; the docstring
above it is not counted. It ends at the last non-blank line before the next declaration, docstring, module or block
comment, or command at column 0 (`section`, `namespace`, `end`, `open`, `variable`, `universe`, `set_option`, a
`#`-command, ...). Comment lines inside a proof count; line comments at column 0 after the last line of code do not.
Prints `file:line name lines` for each declaration of `--max` lines or more and exits 1 if there is any."""
import pathlib, re, sys

MOD = r"(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)"
KW = r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|example)"
DECL = re.compile(rf"^(?:@\[[^\]]*\]\s*)*(?:{MOD}\s+)*{KW}\b\s*(\S*)")
PREFIX = re.compile(rf"^(?:@\[[^\]]*\]\s*)*(?:{MOD}\s*)*$")  # an attribute/modifier line with no keyword
BOUNDARY = re.compile(
    r"^(?:section|namespace|end|open|variable|universe|set_option|omit|include|attribute|mutual|notation|"
    r"infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|export|import|module|public|"
    r"local\s+(?:notation|infix|infixl|infixr|prefix|postfix|macro|syntax|attribute)|"
    r"scoped\s+(?:notation|infix|infixl|infixr|prefix|postfix|macro|syntax|attribute))\b|^#|^/-")


def declarations(path):
    """Yield (first line, name, number of lines) for each declaration of the file."""
    lines = path.read_text().splitlines()
    n, i, cur = len(lines), 0, None  # cur = [first line (0-based), name, last line of code (0-based)]
    out = []

    def close():
        nonlocal cur
        if cur is not None: out.append((cur[0] + 1, cur[1], cur[2] - cur[0] + 1))
        cur = None

    while i < n:
        line = lines[i]
        if line.startswith("/-"):  # docstring, module comment or block comment at column 0: skip to its end
            close()
            while i < n and "-/" not in lines[i]: i += 1
            i += 1; continue
        m = DECL.match(line)
        start = i
        if not m and line.strip() and PREFIX.match(line):  # attributes/modifiers alone on the lines above the keyword
            j = i + 1
            while j < n and lines[j].strip() and PREFIX.match(lines[j]): j += 1
            if j < n: m = DECL.match(lines[j])
            if m: i = j
        if m:
            close()
            name = m.group(1).split("(")[0].split("{")[0].split("[")[0].rstrip(":") or "<anonymous>"
            if not re.match(r"[A-Za-z_«]", name): name = "<anonymous>"
            cur = [start, name, i]
        elif BOUNDARY.match(line):
            close()
        elif cur is not None and line.strip() and not line.startswith("--"):
            cur[2] = i
        i += 1
    close()
    return out


def main(argv):
    mx, paths, k = 200, [], 0
    while k < len(argv):
        if argv[k] == "--max": mx = int(argv[k + 1]); k += 2
        else: paths.append(argv[k]); k += 1
    files = []
    for p in map(pathlib.Path, paths or ["LaplacianGrowth"]):
        files += sorted(p.rglob("*.lean")) if p.is_dir() else [p]
    count, longest, bad = 0, (0, ""), []
    for f in files:
        for first, name, length in declarations(f):
            count += 1
            if length > longest[0]: longest = (length, name)
            if length >= mx: bad.append((str(f), first, name, length))
    if count == 0: print("decl_length: NO DECLARATION FOUND"); return 2
    if bad:
        for f, first, name, length in sorted(bad): print(f"{f}:{first} {name} {length}")
        return 1
    print(f"decl_length: OK ({count} declarations, longest {longest[0]} lines: {longest[1]})"); return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
