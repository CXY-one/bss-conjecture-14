"""Exact rational GRevLex scans for seeded linear extensions of the PBW block poset."""

import argparse
import json
import random
from pathlib import Path

import numpy as np

from slices import columns, grouped_scan, inherited, next_words


def random_order(d, n, seed):
    base = columns(d, n)
    blocks = {v[4]: [] for v in base}
    for v in base:
        blocks[v[4]].append(v)
    pending = sorted(blocks)
    pull = []
    rng = random.Random(seed)
    while pending:
        eligible = [a for a in pending if not any(a != b and a & b == b for b in pending)]
        choice = rng.choice(eligible)
        pull.append(choice)
        pending.remove(choice)
    inversions = sum(a.bit_count() > b.bit_count() for i, a in enumerate(pull) for b in pull[i+1:])
    assert all(a & b != b for i, a in enumerate(pull) for b in pull[i+1:])
    return [v for a in reversed(pull) for v in blocks[a]], inversions


def scan(d, n, seed, bound):
    data, rank_inversions = random_order(d, n, seed)
    words = np.empty((1, 0), np.uint8)
    graph = np.zeros(1, np.bool_)
    stats = []
    for k in range(1, bound + 1):
        words = next_words(words, len(data), k)
        parent = inherited(words, graph)
        graph, toric = grouped_scan(words, data, parent)
        minimal = words[graph & ~parent]
        repeated = minimal[(minimal[:, 1:] == minimal[:, :-1]).any(axis=1)]
        stats.append({'degree': k, 'words': len(words), 'graph_minimals': len(minimal),
                      'symmetric_difference_with_toric': int((graph != toric).sum()),
                      'nonsquarefree_minimals': [list(map(int, w)) for w in repeated]})
        if len(repeated):
            print('COUNTEREXAMPLE', d,n,seed,k,[data[i][0] for i in repeated[0]],flush=True)
            break
    return {'d': d, 'n': n, 'seed': seed, 'different_rank_inversions_in_pull': rank_inversions,
            'decreasing_GRevLex_variable_order': [x[0] for x in data], 'degrees': stats}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('d',type=int)
    p.add_argument('n',type=int)
    p.add_argument('--seeds',type=int,required=True,nargs='+')
    p.add_argument('--degree',type=int,default=4)
    p.add_argument('--output',type=Path,required=True)
    a = p.parse_args()
    runs = []
    for seed in a.seeds:
        entry = scan(a.d, a.n, seed, a.degree)
        runs.append(entry)
        a.output.write_text(json.dumps(runs, separators=(',', ':'))+'\n', encoding='utf8')
        print(a.d,a.n,seed,'cross-rank inversions',entry['different_rank_inversions_in_pull'],
              [(v['degree'],v['graph_minimals'],len(v['nonsquarefree_minimals']))
               for v in entry['degrees']],flush=True)
        if entry['degrees'][-1]['nonsquarefree_minimals']:
            break
