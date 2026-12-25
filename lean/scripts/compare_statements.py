"""Compare declaration statements of a Lean tree with a frozen copy.

Usage: compare_statements.py FROZEN_LEAN_DIR CURRENT_LEAN_DIR [FILE ...]
For each frozen file, every `theorem`/`lemma` statement (the text before the frozen `:= by sorry`, which
may itself contain `let x := ...`) and every `def`/`structure`/
`abbrev`/`instance` in full (text up to the next declaration) must appear unchanged (whitespace-normalized,
comments removed) in the current file.
The lines that change what a statement means without being part of it (`variable`, `omit`, `include`,
`open`, `universe`, `set_option`, `attribute`, `local`) are attached to the next declaration: the frozen
ones must be there, and added ones are listed as NOTE for a reader to check. Proof bodies may change. Exits 1 on any difference."""
import re, sys, pathlib

DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma|def|structure|abbrev|instance|class)\s+([^\s:({\[]+)', re.M)

def strip_comments(s):
    s = re.sub(r'/-.*?-/', '', s, flags=re.S)
    return re.sub(r'--[^\n]*', '', s)

def decls(text):
    text = strip_comments(text)
    out = {}
    ms = list(DECL.finditer(text))
    for k, m in enumerate(ms):
        end = ms[k + 1].start() if k + 1 < len(ms) else len(text)
        body = text[m.start():end]
        body = re.split(r'^(?:end\b|namespace\b|section\b|open\b|variable\b|omit\b|include\b|universe\b|set_option\b)', body, flags=re.M)[0]
        out[m.group(2)] = ' '.join(body.split())
    return out

CTX = re.compile(r'^(?:(?:variable|omit|include|open|universe|set_option|attribute|local)\b[^\n]*(?:\n[ \t]+[^\n]*)*)', re.M)

def context(text):
    # All context commands before each declaration, in order (a superset of its scope: sections ignored).
    text = strip_comments(text)
    cmds = [(m.start(), ' '.join(m.group(0).split())) for m in CTX.finditer(text)]
    out, last = {}, 0
    for m in DECL.finditer(text):
        out[m.group(2)] = [c for pos, c in cmds if last <= pos < m.start()]
        last = m.start()
    return out

def same(sig, cur):
    for tail in (':= by sorry', ':= sorry'):
        if sig.endswith(tail):
            return cur.startswith(sig[:-len(tail)] + ':=')
    return sig == cur

frozen, current = map(pathlib.Path, sys.argv[1:3])
files = sys.argv[3:] or [str(p.relative_to(frozen)) for p in frozen.rglob('*.lean')]
bad = 0
for f in sorted(files):
    a = decls((frozen / f).read_text())
    cp = current / f
    b = decls(cp.read_text()) if cp.exists() else {}
    for name, sig in a.items():
        if name not in b:
            print(f'MISSING {f}: {name}'); bad += 1
        elif not same(sig, b[name]):
            print(f'CHANGED {f}: {name}\n  frozen:  {sig[:300]}\n  current: {b[name][:300]}'); bad += 1
    if b:
        ca, cb = context((frozen / f).read_text()), context(cp.read_text())
        names = list(cb)
        prev = -1
        for name in a:
            if name not in cb:
                continue
            k = names.index(name)
            # commands since the previous frozen declaration, helpers in between included
            got = [c for n in names[prev + 1:k + 1] for c in cb[n]]
            prev = k
            left = list(got)
            for c in ca[name]:
                if c in left:
                    left.remove(c)
                else:
                    print(f'CHANGED {f}: context of {name}: missing {c[:200]}'); bad += 1
            for c in left:
                print(f'NOTE {f}: new context before {name}: {c[:200]}')
            if [c for c in cb[name] if c.startswith(('omit', 'include'))] != \
                    [c for c in ca[name] if c.startswith(('omit', 'include'))]:
                print(f'CHANGED {f}: omit/include of {name}'); bad += 1
    print(f'{f}: {len(a)} frozen declarations checked')
print('RESULT: ' + ('FAIL' if bad else 'MATCH') + f' ({bad} differences)')
sys.exit(1 if bad else 0)
