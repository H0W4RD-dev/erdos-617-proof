"""Read the compact integer trees in the single-file Lean proof. No additional packages."""
from pathlib import Path
import argparse,collections,hashlib,json,re

tree_pat=re.compile(r'\(Bits\.readTree (\d+) (0x[0-9a-f]+)\)')
decl_pat=re.compile(r'(?:def|theorem|lemma) (\S+)')
keys7='rJ rP rO rT rX rY rI'.split()
keys11='jv pv ov tv xv yv iv w1 w2 t1 dist'.split()

def decoded(fuel,word):
    """Read a canonical encoding. Return nested tuples and the actual height."""
    code=word&15
    if not code:
        return (word>>4,),0
    if fuel<=0:raise ValueError('insufficient height')
    # The stored coordinate is one-based. Bits.readTree applies Fin.ofNat
    # to its predecessor at the dimension of the enclosing declaration.
    axis=code-1
    cut=(word>>4)&0xffffff
    size=(word>>28)&65535
    payload=word>>44
    lhs=payload&((1<<size)-1)
    if size!=max(1,lhs.bit_length()):raise ValueError('left width')
    left,dl=decoded(fuel-1,lhs)
    right,dr=decoded(fuel-1,payload>>size)
    return (axis,cut,left,right),1+max(dl,dr)

def encode(tree):
    if len(tree)==1:return tree[0]<<4
    axis,m,left,right=tree
    a,b=encode(left),encode(right)
    width=max(a.bit_length(),1)
    return (axis+1)|(m<<4)|(width<<28)|(a<<44)|(b<<(44+width))

def leaves(tree):
    if len(tree)==1:
        yield tree[0]
    else:
        yield from leaves(tree[2])
        yield from leaves(tree[3])

def record(kind,n):
    if kind=='raw':return {'payload':n}
    fields,base=(keys7,2**20) if kind=='move' else (keys11,10**6)
    parts={}
    for key in fields:
        n,digit=divmod(n,base)
        parts[key]=digit
    if n:raise ValueError('excess digits')
    return parts

def records(src):
    parts=src.read_text(encoding='utf8').splitlines()
    label=''
    for i,s in enumerate(parts):
        hit=decl_pat.match(s)
        if hit:label=hit[1]
        match=tree_pat.search(s)
        if not match:continue
        if s.count('Bits.readTree ')!=1:raise ValueError('more than one tree per line')
        code=int(match[2],0)
        depth=int(match[1])
        tree,actual=decoded(depth,code)
        if depth!=actual or code!=encode(tree):
            raise ValueError('round trip failed at '+str(i+1))
        kind='move' if 'Move.read,' in parts[i-1] else 'bid' if ': Entry := .cert' in parts[i-2] else 'raw'
        yield i+1,label,kind,depth,tree

def summary(src):
    totals=collections.Counter()
    for no,name,kind,height,t in records(src):
        totals['trees']+=1
        totals[kind+'_trees']+=1
        for x in leaves(t):
            record(kind,x)
            totals[kind+'_leaves']+=1
            totals['leaves']+=1
        totals['max_height']=max(height,totals['max_height'])
    if not totals['trees']:raise ValueError('no compact trees')
    return dict(solution_sha256='sha256:'+hashlib.sha256(src.read_bytes()).hexdigest(),**totals)

def outline(tree,kind,pad=''):
    if len(tree)==1:
        print(pad+' '.join(f'{k}={v}' for k,v in record(kind,tree[0]).items()))
        return
    j,m,left,right=tree
    print(f'{pad}split coordinate {j} at {m}')
    outline(left,kind,pad+'  ')
    outline(right,kind,pad+'  ')

def main():
    root=Path(__file__).resolve().parent
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('name',nargs='?',help='Source line number or exact short name of a tree declaration.')
    ap.add_argument('--file',type=Path,default=root/'Solution.lean')
    args=ap.parse_args()
    if not args.name:
        data=summary(args.file)
        print(json.dumps(data,indent=2))
        return
    matches=0
    for no,name,kind,depth,t in records(args.file):
        if args.name in (str(no),name):
            print(f'L{no}   {name}   height {depth}   {len(list(leaves(t)))} leaves')
            outline(t,kind)
            matches+=1
    if not matches:ap.error('no matching integer tree')
if __name__=='__main__':main()
