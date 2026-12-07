"""Form checks: line lengths, code spans broken across lines, Lean-like code spans of README.md
that do not occur in Suggested.lean, and local Markdown links."""
import re, sys, os
readme = open('README.md').read()
lean = open('Suggested.lean').read()
bad = 0
for fn in ['README.md', 'notes.md', 'Suggested.lean']:  # body.md: PR text, one line per paragraph
    if not os.path.exists(fn): continue
    for i, l in enumerate(open(fn).read().split('\n'), 1):
        if len(l) > 100:
            print(f"{fn}:{i}: line of {len(l)} characters"); bad += 1
        if fn.endswith('.md') and l.count('`') % 2 == 1:
            print(f"{fn}:{i}: odd number of backticks"); bad += 1
spans = re.findall(r'`([^`\n]+)`', readme)
ident = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*[A-Za-z0-9_']$")
allowed = {"Suggested.lean", "b_j", "b_i", "c_k"}
missing = sorted({s for s in spans if ident.match(s) and len(s) > 2 and s not in lean and s not in allowed})
for s in missing:
    print("code span not in Suggested.lean:", s); bad += 1
for m in re.findall(r'^\[[^\]]+\]:\s*\n?\s*(\S+)', readme, re.M):
    print("link target", m)
print("problems:", bad)
