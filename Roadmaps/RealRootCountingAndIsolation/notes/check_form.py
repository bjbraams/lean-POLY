"""Form checks: line lengths, code spans on one line, Lean-like spans present in Suggested.lean,
no tables, link targets on main."""
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
lean = open(os.path.join(root, 'Suggested.lean')).read()
words = set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*", lean))
problems = []
for name in ['README.md', 'body.md', 'notes.md', 'Suggested.lean']:
    path = os.path.join(root, name)
    if not os.path.exists(path):
        continue
    for i, line in enumerate(open(path).read().splitlines(), 1):
        if len(line) > 100 and not (name == 'body.md'):
            problems.append('%s:%d: line length %d' % (name, i, len(line)))
        if name.endswith('.md'):
            if line.count('`') % 2:
                problems.append('%s:%d: odd number of backticks' % (name, i))
            if re.match(r'^\s*\|.*\|\s*$', line):
                problems.append('%s:%d: table row' % (name, i))
readme = open(os.path.join(root, 'README.md')).read()
lean_like = 0
for span in re.findall(r'`([^`]+)`', readme):
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", span) and ('_' in span or '.' in span or
                                                         re.search(r'[a-z][A-Z]', span)):
        lean_like += 1
        if span not in words and not any(w.endswith('.' + span) for w in words):
            problems.append('README: span `%s` not in Suggested.lean' % span)
for link in re.findall(r'\]: (\S+)', readme):
    problems.append('link to check on main: %s' % link)
print('Lean-like code spans checked:', lean_like)
print('\n'.join(problems) if problems else 'no problems')
