"""Truncated initial ideals in explicitly ordered chart coordinates, over F_p or Q.

The chart columns are t times minors of a 3 x (n-3) matrix, and s times
its entries or 1.  Their common diagonal terms parametrize the toric model.
A PBW tuple corresponds to an antichain of the grid with order
(i,j) <= (i',j') iff i >= i' and j <= j'. The variable order is decreasing
cardinality of the generated down-ideal then reverse tuple order (p before q).
It is a stated linear extension, including an explicit choice for ties.
Enumerating standard monomials from smallest to largest in each homogeneous
degree reduces initial-ideal membership to linear algebra. Only degrees up to
the command-line bound are tested. Use --p 0 for exact rational arithmetic.
Parameter monomials have base-8 packing, so degree bounds above 7 are rejected.
"""
import argparse
import itertools as it
import time
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction

@dataclass
class Column:
    label: str
    rows: int
    cols: int
    q: int
    terms: tuple


def chart(n):
    grid = [(i,j) for i in range(3) for j in range(n-3)]
    bit = lambda i,j: 1 << (3*(i*(n-3)+j))
    columns = []
    for k in range(4):
        for r in it.combinations(range(3),k):
            for c in it.combinations(range(n-3),k):
                diag = list(zip(r,c))
                rank = sum(any(i>=ii and j<=jj for ii,jj in diag) for i,j in grid)
                tuple_ = tuple(c[r.index(i)]+4 if i in r else i+1 for i in range(3))
                terms = []
                for perm in it.permutations(c):
                    inversions = sum(a>b for h,a in enumerate(perm) for b in perm[h+1:])
                    terms.append((sum(bit(i,j) for i,j in zip(r,perm)),(-1)**inversions))
                for q in (range(2) if k<=1 else range(1)):
                    col = Column(('pq'[q])+str(tuple_),sum(1<<(3*i) for i in r),sum(1<<(3*j) for j in c),q,tuple(terms))
                    columns.append(((rank,tuple_,-q), col))
    return [c for _,c in sorted(columns,key=lambda t:t[0],reverse=True)]


def monomials(degree, n):
    if degree == 0:
        yield ()
        return
    for j in range(n-1,-1,-1):
        for word in monomials(degree-1,j+1):
            yield (j,)+word


def image(cols):
    val = {0:1}
    for c in cols:
        product = defaultdict(int)
        for a, coef in val.items():
            for b, sign in c.terms:
                product[a+b] += coef*sign
        val = {a:z for a,z in product.items() if z}
    return val


def independent(row, pivots, p):
    while row:
        a = min(row)
        coeff = row[a]%p if p else row[a]
        if not coeff:
            del row[a]
            continue
        previous = pivots.get(a)
        if previous is None:
            if p:
                inv = pow(coeff,-1,p)
                pivots[a] = {b: z*inv%p for b,z in row.items() if z%p}
            elif coeff == 1 or coeff == -1:
                pivots[a] = {b: z*coeff for b,z in row.items()}
            else:
                pivots[a] = {b: Fraction(z,coeff) for b,z in row.items()}
            return True
        for b,z in previous.items():
            v = row.get(b,0)-coeff*z
            if p: v %= p
            if v: row[b]=v
            else: row.pop(b,None)
    return False


def run(n, deg, p):
    from sympy import isprime
    assert n>=6 and 1<=deg<=7 and (p == 0 or isprime(p))
    cols = chart(n)
    print(f'graph=(3,{n}) variables={len(cols)} characteristic={p} max_degree={deg}',flush=True)
    prev_g,prev_t = set(),set()
    for k in range(1,deg+1):
        pivots = defaultdict(dict)
        fibres = set()
        present_g,present_t = set(),set()
        counts = dict(G=Counter(),T=Counter())
        first_bad = {}
        different = 0
        st=time.monotonic()
        for w in monomials(k,len(cols)):
            fac = [cols[i] for i in w]
            immediate = [w[:j]+w[j+1:] for j in range(k)] if k>1 else []
            rg,rt = any(u in prev_g for u in immediate),any(u in prev_t for u in immediate)
            multideg = (sum(c.rows for c in fac),sum(c.cols for c in fac),sum(c.q for c in fac))
            tr_key = (multideg[2],sum(c.terms[0][0] for c in fac))
            lt_t = rt or tr_key in fibres
            if not lt_t: fibres.add(tr_key)
            lt_g = rg or not independent(image(fac),pivots[multideg],p)
            different += lt_g != lt_t
            for name, lt, redundant, store in [('G', lt_g, rg, present_g),('T', lt_t, rt, present_t)]:
                if not lt: continue
                if k < deg: store.add(w)
                counts[name]['all']+=1
                if redundant: continue
                counts[name]['minimal']+=1
                if len(set(w)) != k:
                    counts[name]['bad']+=1
                    first_bad.setdefault(name,w)
        for name,cnt in counts.items():
            print(f"{name} degree={k} initial_monomials={cnt['all']} new_minimal={cnt['minimal']} nonsquarefree_minimal={cnt['bad']}",flush=True)
            if name in first_bad: print('example',[cols[i].label for i in first_bad[name]],flush=True)
        print(f'degree={k} symmetric_difference={different} seconds={time.monotonic()-st:.3f}',flush=True)
        prev_g,prev_t=present_g,present_t

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--n',type=int,default=10);a.add_argument('--degree',type=int,default=3);a.add_argument('--p',type=int,default=32003)
    args=a.parse_args();run(args.n,args.degree,args.p)
