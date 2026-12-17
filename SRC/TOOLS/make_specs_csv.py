#!/usr/bin/env python3
"""Regenerate specs.csv from the PRIMARY spec docstrings, so the two always say the same thing.

    python3 SRC/TOOLS/make_specs_csv.py > specs.csv          (from the repository root)

Reads SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/<Folder>/<Group>.lean. Column A is the folder's
category label (CATS: the folder `PrivacyAndSecurity` is "Privacy & Security"). A group's topic is its file
name in normal English (`SaveStates` → `Save states`); spec order is file order (higher-level specs first). Column D
is the full name of the proof, `NesProofs.<name>`: the short names also exist as the original
theorems in the `Nes.*` namespaces, so they would be ambiguous."""
import csv, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LEAN', 'SPEC', 'NesSpec', 'SPECS_FOR_HUMANS')
# (folder, category label) in display order. A folder name is a Lean module component.
CATS = [('PrivacyAndSecurity', 'Privacy & Security'), ('Stability', 'Stability'), ('Correctness', 'Correctness')]
ORDER = os.path.join(ROOT, 'ORDER')   # optional: group file names, one per line, in display order

def specs(path):
    text = open(path, encoding='utf-8').read()
    name = os.path.basename(path)[:-5]
    words = re.findall(r'[A-Z]+[0-9]*(?![a-z])|[A-Z][a-z0-9]*|[0-9]+', name)
    topic = ' '.join([words[0]] + [w if w.isupper() and len(w) > 1 else w.lower() for w in words[1:]])
    out = []
    for m in re.finditer(r'/--PRIMARY SPEC\n(.*?)\n-/\ndef (\S+) : Prop', text, re.S):
        name = m.group(2).removeprefix('_root_.').removeprefix('NesSpec.')
        out.append((' '.join(m.group(1).split()), name))
    return topic, out

order = [l.strip() for l in open(ORDER)] if os.path.exists(ORDER) else []
w = csv.writer(sys.stdout, lineterminator='\n')
w.writerow(['Folder', 'Topic', 'Specification description', 'Lean name'])
for folder, label in CATS:
    w.writerow([label, '', '', ''])
    d = os.path.join(ROOT, folder)
    files = sorted(f for f in os.listdir(d) if f.endswith('.lean')) if os.path.isdir(d) else []
    files.sort(key=lambda f: order.index(f[:-5]) if f[:-5] in order else len(order))
    for f in files:
        topic, items = specs(os.path.join(d, f))
        if not items: continue
        w.writerow(['', topic, '', ''])
        for desc, name in items:
            w.writerow(['', '', desc, 'NesProofs.' + name])
