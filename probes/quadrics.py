"""Produce a basis of the full quadratic kernel for a dehomogenized GB run."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from flint import fmpq
from graded_probe_exact import bss_poset
from slices import columns


def arrange(d, n, order):
    data = columns(d,n)
    if order == 'published':
        position = {a:i for i,a in enumerate(bss_poset(n,d))}
        data.sort(key=lambda col:(position[tuple(sorted(col[0][1]))],col[0][0]))
    elif order == 'idealmask':
        data.sort(key=lambda col:(-col[-1],col[0][0]))
    elif order != 'baseline':
        raise ValueError(order)
    assert data[-1][0]==('q',tuple(range(1,d+1)))
    assert len({c[0] for c in data})==len(data)
    # Strict inclusion of downsets implies decreasing position in the list.
    assert all(a[-1]!=b[-1] and a[-1]&b[-1]!=a[-1] or a[-1]==b[-1]
               for a,b in combinations(data,2))
    return data


def subtract(row,pivot,coeff):
    for mon,value in pivot.items():
        z=row.get(mon,0)-coeff*value
        if z: row[mon]=z
        else: row.pop(mon,None)


def quadratic_relations(data,toric):
    pivots=defaultdict(dict)
    for j in reversed(range(len(data))):
        for i in reversed(range(j+1)):
            terms_i,terms_j = data[i][1],data[j][1]
            if toric: terms_i,terms_j=terms_i[:1],terms_j[:1]
            row=defaultdict(int)
            for x,a in terms_i:
                for y,b in terms_j: row[x+y]+=a*b
            row={k:v for k,v in row.items() if v}
            coefficients={(i,j):1}
            block=pivots[data[i][2]+data[j][2]]
            while row:
                x=max(row)
                if x not in block:
                    inv=fmpq(1)/row[x]
                    block[x]=({k:v*inv for k,v in row.items()},
                              {k:v*inv for k,v in coefficients.items()})
                    break
                scale=row[x]
                earlier,relation=block[x]
                subtract(row,earlier,scale)
                subtract(coefficients,relation,scale)
            else:
                yield coefficients


if __name__=='__main__':
    p=ArgumentParser(); p.add_argument('d',type=int); p.add_argument('n',type=int)
    p.add_argument('order',choices=['published','baseline','idealmask']); p.add_argument('output',type=Path)
    args=p.parse_args(); data=arrange(args.d,args.n,args.order)
    args.output.mkdir(parents=True,exist_ok=True)
    label=lambda col: col[0][0]+'_'.join(map(str,col[0][1]))
    for kind in ('G','T'):
        path=args.output/f'{args.d}_{args.n}_{args.order}_{kind}.txt'
        with path.open('w',encoding='ascii') as file:
            print(' '.join(map(label,data)),file=file)
            for relation in quadratic_relations(data,kind=='T'):
                print(' '.join(f'{c} {i+1} {j+1}' for (i,j),c in relation.items()),file=file)
