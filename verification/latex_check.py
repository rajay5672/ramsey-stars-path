"""Sanity check of a LaTeX file: static checks, and optionally a compilation with Tectonic.

Static checks: balanced braces (ignoring \\{ \\} and comments), matching \\begin/\\end, balanced $...$,
\\[...\\], \\(...\\); every \\ref/\\eqref/\\cite key resolves; duplicate labels; every control word is
either defined in the file (\\newcommand, \\newtheorem, \\newtheorem*) or in a whitelist of commands
provided by the packages the file loads (LaTeX kernel, amsart, amsmath, amssymb, geometry, xcolor,
hyperref). Also (added for this version of the paper):
  * the title and abstract must not contain the words "disproof", "refute"/"refutation" or
    "counterexample";
  * the file must not mention temporary folders (the per-user application-data folder, the system temporary
    folders, or a session work folder); the pattern is assembled from pieces below;
  * the TODO markers are listed.

Compilation (only if the path of tectonic.exe is given as the second argument): the file is compiled
with `tectonic -X compile --keep-logs` into a fresh temporary folder; the script reports the exit
code, the number of pages, LaTeX errors, undefined references and citations, multiply defined labels,
overfull and underfull boxes and font warnings, and then copies the PDF next to the .tex file.

Usage: python -X utf8 latex_check.py main.tex [path/to/tectonic.exe]"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter

KNOWN = set("""
documentclass usepackage newtheorem theoremstyle newcommand begin end title author address thanks
maketitle section subsection subsubsection label ref eqref cite bibitem emph textbf textit texttt
textcolor item noindent medskip leavevmode qed href nolinkurl url texorpdfstring caption small
hline textwidth sum le ge leq geq ne neq equiv pmod bmod mod dots cdots ldots cdot times setminus
subseteq subset in notin cup cap bigcup bigl bigr Bigl Bigr left right lfloor rfloor mathbf
mathbb mathcal operatorname quad qquad min max sim mid nmid infty emptyset pm tfrac frac binom
alpha beta gamma delta varepsilon epsilon zeta eta theta iota kappa lambda mu nu xi pi rho sigma
tau phi varphi chi psi omega Gamma Delta Lambda Phi Pi Sigma Theta Omega to mapsto iff text
H item enumerate itemize gather displaystyle chi prime vee wedge not ast star ell approx
multicolumn appendix clearpage normalfont lceil rceil dagger footnotesize
""".split())
ENVS_OK = {"document", "abstract", "theorem", "lemma", "proposition", "corollary", "conjecture",
           "conjectureW", "conjectureM", "definition", "example", "remark", "proof", "equation", "enumerate", "itemize",
           "gather*", "thebibliography", "cases", "table", "tabular", "align", "align*"}
FORBIDDEN_TITLE_ABSTRACT = re.compile(r'disproo?f|refut|counter-?example', re.I)
TEMP_PATHS = re.compile('|'.join(['app' + 'data', 'scratch' + 'pad', r'[\\/]te' + r'mp[\\/]', r'\bte' + r'mp\b']), re.I)


def strip_comments(text):
    out = []
    for line in text.split('\n'):
        m = re.search(r'(?<!\\)%', line)
        out.append(line[:m.start()] if m else line)
    return '\n'.join(out)


def static_checks(path):
    raw = open(path, encoding='utf-8').read()
    t = strip_comments(raw)
    problems = []
    # non-ASCII characters (the file is meant to be plain ASCII LaTeX)
    bad = sorted({c for c in raw if ord(c) > 127})
    print('non-ASCII characters:', bad if bad else 'none')
    # braces
    depth = 0
    line = 1
    for i, c in enumerate(t):
        if c == '\n':
            line += 1
        if c in '{}' and i > 0 and t[i - 1] == '\\' and not (i > 1 and t[i - 2] == '\\'):
            continue
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
            if depth < 0:
                problems.append(f'unmatched }} at line {line}')
                depth = 0
    if depth:
        problems.append(f'{depth} unclosed {{ at end of file')
    print('braces balanced:', depth == 0 and not any('unmatched }' in p for p in problems))
    # environments
    stack = []
    envs = Counter()
    for m in re.finditer(r'\\(begin|end)\{([^}]*)\}', t):
        ln = t.count('\n', 0, m.start()) + 1
        kind, name = m.groups()
        if kind == 'begin':
            stack.append((name, ln))
            envs[name] += 1
        else:
            if not stack or stack[-1][0] != name:
                problems.append(f'\\end{{{name}}} at line {ln} does not match '
                                f'{stack[-1] if stack else "nothing"}')
            else:
                stack.pop()
    if stack:
        problems.append(f'unclosed environments: {stack}')
    print('environments used:', dict(sorted(envs.items())))
    unknown_env = sorted(set(envs) - ENVS_OK)
    print('environments not in the known list:', unknown_env if unknown_env else 'none')
    if unknown_env:
        problems.append(f'unknown environments {unknown_env}')
    # math delimiters: \[ \] and \( \)
    for o, c in ((r'\[', r'\]'), (r'\(', r'\)')):
        no = len(re.findall(re.escape(o), t))
        nc = len(re.findall(re.escape(c), t))
        if no != nc:
            problems.append(f'{o} count {no} != {c} count {nc}')
    # inline $: count unescaped $ per paragraph (ignore $$, none expected)
    if '$$' in t:
        problems.append('display $$ used')
    for k, par in enumerate(re.split(r'\n\s*\n', t)):
        n = len(re.findall(r'(?<!\\)\$', par))
        if n % 2:
            first = par.strip().split('\n')[0][:70]
            problems.append(f'odd number of $ in paragraph starting: {first!r}')
    # labels / refs / cites
    labels = re.findall(r'\\label\{([^}]*)\}', t)
    dup = sorted({x for x in labels if labels.count(x) > 1})
    if dup:
        problems.append(f'duplicate labels {dup}')
    refs = re.findall(r'\\(?:eq)?ref\{([^}]*)\}', t)
    missing = sorted(set(refs) - set(labels))
    if missing:
        problems.append(f'undefined refs {missing}')
    bib = re.findall(r'\\bibitem(?:\[[^]]*\])?\{([^}]*)\}', t)
    cites = []
    for m in re.finditer(r'\\cite(?:\[[^]]*\])?\{([^}]*)\}', t):
        cites += [x.strip() for x in m.group(1).split(',')]
    missc = sorted(set(cites) - set(bib))
    if missc:
        problems.append(f'undefined citations {missc}')
    print(f'labels: {len(labels)}, refs: {len(refs)} ({len(set(refs))} distinct), '
          f'all resolve: {not missing}')
    print('labels never referenced:', sorted(set(labels) - set(refs)))
    print(f'bibitems: {len(bib)}, citations: {len(cites)} ({len(set(cites))} distinct), '
          f'all resolve: {not missc}')
    print('bibitems never cited:', sorted(set(bib) - set(cites)))
    # macros
    defined = set(re.findall(r'\\newcommand\{\\([A-Za-z]+)\}', t))
    defined |= set(re.findall(r'\\newtheorem\*?\{([A-Za-z]+)\}', t))
    used = Counter(re.findall(r'\\([A-Za-z]+)', t))
    unknown = sorted(c for c in used if c not in KNOWN and c not in defined)
    print('custom macros defined:', sorted(defined))
    print('control words used:', len(used), '; not defined and not in the package whitelist:',
          unknown if unknown else 'none')
    if unknown:
        problems.append(f'unknown macros {unknown}')
    # title and abstract wording
    title = re.search(r'\\title(?:\[[^]]*\])?\{(.*?)\}\s*\n', t, re.S)
    abstract = re.search(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', t, re.S)
    ta = (title.group(0) if title else '') + (abstract.group(1) if abstract else '')
    hits = sorted({m.group(0) for m in FORBIDDEN_TITLE_ABSTRACT.finditer(ta)})
    print('title found:', bool(title), '; abstract found:', bool(abstract),
          '; forbidden words (disproof/refute/counterexample) in title or abstract:', hits if hits else 'none')
    if hits or not title or not abstract:
        problems.append(f'title/abstract check failed: {hits}')
    # temporary folders
    tmp = [(raw.count('\n', 0, m.start()) + 1, m.group(0)) for m in TEMP_PATHS.finditer(raw)]
    print('mentions of temporary folders:', tmp if tmp else 'none')
    if tmp:
        problems.append(f'temporary folders mentioned: {tmp}')
    print('TODO markers:', len(re.findall(r'\\TODO\{', t)))
    for m in re.finditer(r'\\TODO\{', t):
        ln = t.count('\n', 0, m.start()) + 1
        print(f'  line {ln}: {raw.split(chr(10))[ln - 1].strip()[:100]}')
    return problems


def compile_check(path, tectonic):
    problems = []
    src_dir = os.path.dirname(os.path.abspath(path))
    name = os.path.splitext(os.path.basename(path))[0]
    out = tempfile.mkdtemp(prefix='latexcheck_')
    try:
        ver = subprocess.run([tectonic, '--version'], capture_output=True, text=True).stdout.strip()
        print('\n----- compilation -----')
        print('engine:', ver)
        print('command: tectonic -X compile', os.path.basename(path), '--keep-logs --outdir <fresh temporary folder>')
        p = subprocess.run([tectonic, '-X', 'compile', os.path.basename(path), '--keep-logs',
                            '--outdir', out], cwd=src_dir, capture_output=True, text=True)
        print('exit code:', p.returncode)
        if p.returncode != 0:
            problems.append(f'tectonic exit code {p.returncode}')
            print(p.stderr[-3000:])
        logf = os.path.join(out, name + '.log')
        log = open(logf, encoding='utf-8', errors='replace').read() if os.path.exists(logf) else ''
        pages = re.search(r'Output written on .*?\((\d+) pages?', log)
        print('pages:', pages.group(1) if pages else 'unknown')
        errors = re.findall(r'^! .*', log, re.M)
        undef_ref = re.findall(r"Reference `([^']*)' on page \d+ undefined", log)
        undef_cit = re.findall(r"Citation `([^']*)' on page \d+ undefined", log)
        multi = re.findall(r"Label `([^']*)' multiply defined", log)
        overfull = re.findall(r'^Overfull \\[hv]box \(([\d.]+)pt too \w+\)[^\n]*lines? ([\d-]+)', log, re.M)
        underfull = re.findall(r'^Underfull \\[hv]box', log, re.M)
        fonts = sorted(set(re.findall(r'LaTeX Font Warning: (.*)', log)))
        rerun = 'Rerun to get' in log.split('Output written')[-1] if log else False
        print('LaTeX errors:', errors if errors else 'none')
        print('undefined references:', sorted(set(undef_ref)) if undef_ref else 'none')
        print('undefined citations:', sorted(set(undef_cit)) if undef_cit else 'none')
        print('multiply defined labels:', sorted(set(multi)) if multi else 'none')
        print('overfull boxes:', [(f'{w}pt', f'lines {ln}') for w, ln in overfull] if overfull else 'none')
        print('underfull boxes:', len(underfull))
        print('font warnings:', fonts if fonts else 'none')
        print('"Rerun" request after the last pass:', rerun)
        if errors or undef_ref or undef_cit or multi or not pages:
            problems.append('compilation problems (see above)')
        pdf = os.path.join(out, name + '.pdf')
        if os.path.exists(pdf):
            shutil.copyfile(pdf, os.path.join(src_dir, name + '.pdf'))
            print(f'PDF copied next to the .tex file as {name}.pdf ({os.path.getsize(pdf)} bytes)')
        else:
            problems.append('no PDF produced')
    finally:
        shutil.rmtree(out, ignore_errors=True)
    return problems


def main():
    path = sys.argv[1]
    problems = static_checks(path)
    if len(sys.argv) > 2:
        problems += compile_check(path, sys.argv[2])
    print('PROBLEMS:', len(problems))
    for p in problems:
        print('  ', p)


if __name__ == '__main__':
    main()
