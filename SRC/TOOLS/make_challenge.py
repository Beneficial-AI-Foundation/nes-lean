#!/usr/bin/env python3
"""Regenerate the VeriApps Challenge from specs.csv and the PRIMARY spec files.

    python3 SRC/TOOLS/make_challenge.py          (from anywhere; run make_specs_csv.py first)

Writes SRC/LEAN/SPEC/Challenge.lean and SRC/LEAN/SPEC/Challenge/: every PRIMARY spec as
`theorem NesProofs.<name> : NesSpec.<name> := sorry`, one topic file per topic of specs.csv, with
the specs.csv text as its docstring, and unchanged copies of the SPECS_FOR_HUMANS files in
Challenge/Definitions/. A topic file sits in its category's SPECS_FOR_HUMANS folder name
(`Challenge/PrivacyAndSecurity/`), not under the category label, which is not a module name. VeriLib's certificate checks that the proofs in PROOF prove exactly
these statements. Nothing here is written by hand, so change the specs, not these files."""
import csv, re, shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / 'SRC/LEAN/SPEC'
HUMANS = Path('NesSpec/SPECS_FOR_HUMANS')
OUT = SPEC / 'Challenge'

def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding='utf-8', newline='\n')

# Which spec file defines each PRIMARY spec.
home = {}
for path in sorted((SPEC / HUMANS).rglob('*.lean')):
    for name in re.findall(r'/--PRIMARY SPEC\n.*?\n-/\ndef (\S+) : Prop', path.read_text(encoding='utf-8'), re.S):
        home[name.removeprefix('_root_.').removeprefix('NesSpec.')] = path.relative_to(SPEC)

category, topic, topics = '', '', {}
with open(ROOT / 'specs.csv', encoding='utf-8', newline='') as stream:
    for folder, heading, text, name in list(csv.reader(stream))[1:]:
        category, topic = folder or category, heading or topic
        if name:
            topics.setdefault((category, topic), []).append((text, name.removeprefix('NesProofs.')))
assert sorted(home) == sorted(n for claims in topics.values() for _, n in claims), 'specs.csv is out of date'

shutil.rmtree(OUT, ignore_errors=True)
modules = []
for (category, topic), claims in topics.items():
    files = {home[name] for _, name in claims}
    assert len(files) == 1, (topic, files)
    source = files.pop()
    write(OUT / 'Definitions' / source, (SPEC / source).read_text(encoding='utf-8'))
    stem, folder = topic.replace(' ', '_'), source.relative_to(HUMANS).parts[0]
    modules.append(f'Challenge.{folder}.{stem}')
    body = ''.join(f'/-- {text} -/\ntheorem {name} : NesSpec.{name} := sorry\n\n' for text, name in claims)
    write(OUT / folder / f'{stem}.lean',
          f"import Challenge.Definitions.{'.'.join(source.with_suffix('').parts)}\n\n"
          f'namespace NesProofs\n\n{body}end NesProofs\n')
write(SPEC / 'Challenge.lean', ''.join(f'import {module}\n' for module in modules))
