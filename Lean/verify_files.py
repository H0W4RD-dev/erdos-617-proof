"""Check the files of the Mathlib-only distribution offline with Python 3.11 or later."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
count=0
for line in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
    expected, filename=line.split('  ',1)
    with (root/filename).open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=expected:
            raise ValueError('hash mismatch for '+filename)
    count+=1
info=json.loads((root/'Checks.json').read_bytes())
if info['check']['audit']['type_sha256']!='sha256:b09f19335b263c526494b75db3aa54d45f08510855a534f9aa0b9e76d6c0aab5':
    raise ValueError('reference type hash')
if not all(info[key]['passed']and info[key]['exit_code']==0 for key in ('build','check')):
    raise ValueError('expected build and audit receipts')
sources=sorted((root/'Erdos617').glob('*.lean'))+[root/'Erdos617.lean']
for src in sources:
    body=src.read_text(encoding='utf8')
    if re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|set_option|run_tac|fcTypeOfName)\b',body):
        raise ValueError('unexpected token in '+src.name)
    imports=re.findall(r'^import (.*)$',body,re.M)
    if len(imports)!=1 or not re.match(r'^(Mathlib|Erdos617\.[A-Za-z0-9]+)$',imports[0]):
        raise ValueError('unexpected import in '+src.name)
print(f'Matched all {count} file hashes. The {len(sources)} proof modules import only Mathlib and this project.')

# Optional cross-check against the exact single file assembled by the challenge.
from argparse import ArgumentParser
ap=ArgumentParser(description=__doc__)
ap.add_argument('--solution',type=Path,help='Path to the complete challenge Solution.lean')
a=ap.parse_args()
mapping=json.loads((root/'SourceMap.json').read_bytes())
full=a.solution.read_bytes() if a.solution else None
if full is not None:
    if 'sha256:'+hashlib.sha256(full).hexdigest()!=mapping['from_solution_sha256']:
        raise ValueError('different version of Solution.lean')
    mainlines=full.splitlines(keepends=True)
records=mapping['files']
if set(root/r['file'] for r in records)!=set(sources[:-1]) or len(records)!=len(sources)-1:
    raise ValueError('incomplete module map')
expected=records[0]['first']
prev='Mathlib'
for rec in records:
    f=root/rec['file']
    first,last,offset=rec['first'],rec['last'],rec['offset']
    if first!=expected or last<first:raise ValueError('noncontiguous source map at '+str(f))
    lines=f.read_bytes().splitlines(keepends=True)
    header=f"import {prev}\n\n/-! {rec['title']}. -/\n\nnamespace Bounty\n\n"
    if b''.join(lines[:first+offset-1])!=header.encode() or b''.join(lines[last+offset:])!=b'end Bounty\n':
        raise ValueError('unexpected chapter boundaries at '+str(f))
    if full is not None and lines[first+offset-1:last+offset]!=mainlines[first-1:last]:
        raise ValueError('chapter differs at '+str(f))
    expected=last+1
    prev='Erdos617.'+f.stem
top=(root/'Erdos617.lean').read_text(encoding='utf8')
if re.findall(r'^import (.*)$',top,re.M)!=[prev]:raise ValueError('final import')
if full is not None:
    intro='  intro r hr V inst dec hn coloring\n'
    tail=b''.join(mainlines[expected-1:]).decode('utf8')
    if tail.count(intro)!=1:raise ValueError('case split not found')
    cases=tail.split(intro)[1].split('\nend Bounty')[0].rstrip()
    explicit=top.split('theorem erdos_617 (')[1].split('theorem erdos_617.variants.r_eq_3')[0]
    if cases.count(' hn ')!=9 or re.sub(r'\bhn\b','hV',cases)!=explicit.split(' := by\n',1)[1].rstrip():
        raise ValueError('different case split')
    print(f"Matched {expected-records[0]['first']:,} lines of supporting proofs byte for byte and all nine cases after renaming the cardinality hypothesis.")
