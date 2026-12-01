"""Enumerate all minimal nonfaces of a fixed PBW pulling triangulation via ZDDs."""

import argparse
from collections import Counter
from functools import lru_cache
import gzip
import itertools
import json
from pathlib import Path

from pulling_fixed import baseline_points, global_inequalities, indices, maximal_masks


class SetFamilies:
    """A zero-suppressed decision diagram. Terminals are empty and {empty}."""

    def __init__(self, variables):
        self.variables = variables
        self.nodes = [(variables, 0, 0), (variables, 0, 0)]
        self.unique = {}

    def node(self, j, lo, hi):
        if hi == 0:
            return lo
        key = (j, lo, hi)
        index = self.unique.get(key)
        if index is None:
            index = len(self.nodes)
            self.nodes.append(key)
            self.unique[key] = index
        return index

    def branches(self, j, a):
        k, lo, hi = self.nodes[a]
        return (lo, hi) if k == j else (a, 0)

    @lru_cache(maxsize=None)
    def apply(self, union, a, b):
        if a == b:
            return a
        if a > b:
            return self.apply(union, b, a)
        if a == 0:
            return b if union else 0
        j = min(self.nodes[a][0], self.nodes[b][0])
        left = self.branches(j, a)
        right = self.branches(j, b)
        return self.node(j, self.apply(union, left[0], right[0]),
                         self.apply(union, left[1], right[1]))

    @lru_cache(maxsize=None)
    def minimal_nonfaces(self, j, a):
        if a == 0:
            return 1
        if j == self.variables:
            return 0
        lo, hi = self.branches(j, a)
        omit = self.minimal_nonfaces(j + 1, lo)
        keep = self.apply(False, lo, self.minimal_nonfaces(j + 1, hi))
        return self.node(j, omit, keep)

    def subsets(self, a, prefix=()):
        if a == 1:
            yield prefix
        elif a != 0:
            j, lo, hi = self.nodes[a]
            yield from self.subsets(lo, prefix)
            yield from self.subsets(hi, prefix + (j,))


def solve(d, n, prefix, check_heads):
    cells = d * (n - d)
    points = baseline_points(d, n)

    def label(point):
        return ('q' if point[2] else 'p') + '_'.join(map(str, point[0][1]))

    if check_heads:
        head_lines = check_heads.read_text().splitlines()
        variable_order = head_lines[0].split()
        points.sort(key=lambda point: -variable_order.index(label(point)))
    labels = list(map(label, points))
    zdd = SetFamilies(len(points))
    facets, _ = global_inequalities(points, cells)
    avoiding = [[h for h in facets if not (h >> i) & 1] for i in range(len(points))]

    @lru_cache(maxsize=None)
    def triangulation(face, dim):
        if face.bit_count() == dim + 1:
            root = 1
            for j in reversed(list(indices(face))):
                root = zdd.node(j, root, root)
            return root
        apex = (face & -face).bit_length() - 1
        root = 0
        for child in maximal_masks({h & face for h in avoiding[apex]}):
            root = zdd.apply(True, root, triangulation(child, dim - 1))
        return zdd.node(apex, root, root)

    complex_root = triangulation((1 << len(points)) - 1, cells + 1)
    relation_root = zdd.minimal_nonfaces(0, complex_root)
    supports = sorted(zdd.subsets(relation_root), key=lambda m: (len(m), m))
    assert len(set(supports)) == len(supports)
    if check_heads:
        expected = {tuple(sorted(labels.index(variable_order[int(j)-1]) for j in line.split()))
                    for line in head_lines[1:] if line}
        assert set(supports) == expected

    ideals = []
    for _, a, _ in points:
        anti = [divmod(i, n - d) for i in indices(a)]
        ideals.append(sum(1 << (i * (n-d) + j) for i in range(d) for j in range(n-d)
                          if any(i >= u and j <= v for u, v in anti)))
    degrees = Counter()
    types = Counter()
    for support in supports:
        degree = len(support)
        degrees[degree] += 1
        incomparables = [0, 0, 0]
        for i, j in itertools.combinations(support, 2):
            if ideals[i] & ideals[j] not in (ideals[i], ideals[j]):
                incomparables[points[i][2] + points[j][2]] += 1
        types[(degree, sum(points[i][2] for i in support), *incomparables)] += 1
    summary = {'d': d, 'n': n, 'order': 'given heads file' if check_heads else 'baseline',
               'number_of_minimal_nonfaces': len(supports), 'by_degree': dict(degrees),
               'published_heads_exact_match': str(check_heads.name) if check_heads else None,
               'type_columns': ['degree', 'q_count', 'incomparable_pp', 'incomparable_pq',
                                'incomparable_qq', 'multiplicity'],
               'types': [list(key)+[count] for key, count in sorted(types.items())]}
    if prefix:
        prefix.with_suffix('.json').write_text(json.dumps(summary, indent=2)+'\n', encoding='utf8')
        # Header lists exact variable names. Remaining lines list zero-based support indices.
        with gzip.GzipFile(filename=str(prefix.with_suffix('.txt.gz')), mode='wb', mtime=0) as output:
            output.write((' '.join(labels)+'\n').encode())
            for support in supports:
                output.write((' '.join(map(str, support))+'\n').encode())
    print(d, n, len(supports), sorted(degrees.items()), 'ZDD nodes', len(zdd.nodes), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--output-prefix', type=Path)
    parser.add_argument('--check-heads', type=Path)
    args = parser.parse_args()
    solve(args.d, args.n, args.output_prefix, args.check_heads)
