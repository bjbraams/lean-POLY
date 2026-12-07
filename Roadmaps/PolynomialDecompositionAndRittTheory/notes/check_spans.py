# Lists README code spans that look like Lean names and do not occur in Suggested.lean.
# Run: python3 -I check_spans.py ../README.md ../Suggested.lean
import re, sys
readme, lean = open(sys.argv[1]).read(), open(sys.argv[2]).read()
names = set(re.findall(r"(?:theorem|def|abbrev|structure)\s+([\w.'ₐ-ₜ]+)", lean))
names |= set(re.findall(r"#check @([\w.'ₐ-ₜ]+)", lean))
short = {n.split('.')[-1] for n in names} | names
# a library name given in a docstring of Suggested.lean also counts as occurring there
names |= set(re.findall(r"[A-Za-z_][\w.'₀-₉]*", lean))
short |= names
bad = set()
for span in re.findall(r"`([^`\n]+)`", readme):
    for tok in re.findall(r"[A-Za-z_][\w.'₀-₉]*", span):
        if ('_' in tok or '.' in tok or (tok[:1].islower() and any(c.isupper() for c in tok))) \
                and tok not in short and tok.split('.')[-1] not in short:
            bad.add(tok)
print(sorted(bad))
lines = [i + 1 for i, l in enumerate(open(sys.argv[1])) if len(l.rstrip('\n')) > 100]
print("long README lines:", lines)
lines = [i + 1 for i, l in enumerate(open(sys.argv[2])) if len(l.rstrip('\n')) > 100]
print("long Lean lines:", lines)
