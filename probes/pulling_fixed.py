"""Exact count and lattice volume for a fixed PBW pulling triangulation.

Only the facets used by pulling are visited. Inclusion-maximal grid subsets
of each width suffice in Feigin's description, by coordinate nonnegativity.
The proof that simplex faces have normalized volume one and the local gcd
formula are in PART2_STRUCTURE_ZH.md, Sections 1-2.
"""

import argparse
import itertools
import json
from functools import lru_cache
from math import gcd
from pathlib import Path

import numpy as np

from pulling_faces import bits, indices, maximal_masks


def baseline_points(d, n):
    width = n - d
    cells = list(itertools.product(range(d), range(width)))
    out = []
    for k in range(min(d, width) + 1):
        for rows in itertools.combinations(range(d), k):
            for cols in itertools.combinations(range(width), k):
                anti = tuple(zip(rows, cols))
                support = bits(i * width + j for i, j in anti)
                size = sum(any(i >= a and j <= b for a, b in anti) for i, j in cells)
                pbw = list(range(1, d + 1))
                for i, j in anti:
                    pbw[i] = j + d + 1
                for q in ((0, 1) if k <= 1 else (0,)):
                    out.append(((size, tuple(pbw), -q), support, q))
    # Ascending order of pull is the reverse of the M2 variable list.
    return sorted(out)


def maximal_width_subsets(cells, antichains):
    widths = np.zeros(1 << cells, dtype=np.uint8)
    for support in antichains:
        widths[support] = support.bit_count()
    for bit in range(cells):
        view = widths.reshape(-1, 2, 1 << bit)
        np.maximum(view[:, 0, :], view[:, 1, :], out=view[:, 1, :])
    maximal = np.ones(1 << cells, dtype=np.bool_)
    for bit in range(cells):
        view = widths.reshape(-1, 2, 1 << bit)
        maximal.reshape(-1, 2, 1 << bit)[:, 0, :] &= view[:, 0, :] < view[:, 1, :]
    return [(int(i), int(widths[i])) for i in np.flatnonzero(maximal) if i]


def global_inequalities(points, cells):
    candidates = {}

    def add(values):
        slab = tuple(bits(i for i, value in enumerate(values) if value == j)
                     for j in range(max(values) + 1))
        candidates[slab[0]] = slab[1:]

    add([q for _, _, q in points])
    add([1 - q for _, _, q in points])
    for j in range(cells):
        add([(a >> j) & 1 for _, a, _ in points])
    maximum_subsets = maximal_width_subsets(cells, [a for _, a, q in points if not q])
    for subset, width in maximum_subsets:
        add([(1 if q else width) - (a & subset).bit_count() for _, a, q in points])
    return {mask: candidates[mask] for mask in maximal_masks(candidates)}, len(maximum_subsets)


def primitive_height(face, apex, slabs):
    if len(slabs) == 1 or slabs[0] & apex:
        return 1
    unit = raw_height = 0
    for height, slab in enumerate(slabs, 1):
        if slab & face:
            unit = gcd(unit, height)
        if slab & apex:
            raw_height = height
    assert raw_height and raw_height % unit == 0
    return raw_height // unit


def triangulate(d, n, order):
    cells = d * (n - d)
    points = baseline_points(d, n)
    if order == 'p-empty-first':
        origin = next(i for i, (_, a, q) in enumerate(points) if a == q == 0)
        points.insert(0, points.pop(origin))
    facets, n_maximum_subsets = global_inequalities(points, cells)
    avoiding = [[(h, slabs) for h, slabs in facets.items() if not (h >> i) & 1]
                for i in range(len(points))]
    bad = None
    node_count = simplex_count = 0

    @lru_cache(maxsize=None)
    def descend(face, dim):
        nonlocal node_count, simplex_count, bad
        node_count += 1
        if face.bit_count() == dim + 1:
            simplex_count += 1
            return 1, 1
        apex = face & -face
        i = apex.bit_length() - 1
        restrictions = {h & face: slabs for h, slabs in avoiding[i]}
        pieces = volume = 0
        for child in maximal_masks(restrictions):
            assert child and child.bit_count() >= dim
            slabs = restrictions[child]
            height = primitive_height(face, apex, slabs)
            if height > 1 and bad is None:
                bad = {'dimension': dim, 'face': list(indices(face)),
                       'facet': list(indices(child)), 'apex': i, 'height': height}
                print('NONUNIT', bad, flush=True)
            number, subvolume = descend(child, dim - 1)
            pieces += number
            volume += height * subvolume
        assert pieces > 0
        return pieces, volume

    number, volume = descend((1 << len(points)) - 1, cells + 1)
    return {'d': d, 'n': n, 'point_order': order, 'dimension': cells + 1,
            'vertices': len(points), 'maximal_nonempty_width_subsets': n_maximum_subsets,
            'facets': len(facets), 'memoized_faces': node_count,
            'memoized_simplex_faces': simplex_count, 'maximal_simplices': number,
            'normalized_volume': volume, 'first_nonunit': bad}


def all_pbw_orders(d, n):
    cells = d * (n - d)
    points = baseline_points(d, n)
    facets, _ = global_inequalities(points, cells)
    qmask = bits(i for i, p in enumerate(points) if p[2])
    ideals = []
    for _, support, _ in points:
        anti = [divmod(i, n - d) for i in indices(support)]
        ideals.append(bits(i * (n - d) + j for i in range(d) for j in range(n - d)
                          if any(i >= a and j <= b for a, b in anti)))
    pred = [bits(j for j in range(len(points))
                 if (ideals[i] != ideals[j] and ideals[j] & ideals[i] == ideals[j])
                 or (ideals[i] == ideals[j] and points[j][2] > points[i][2]))
            for i in range(len(points))]
    avoiding = [[(h, slabs) for h, slabs in facets.items() if not (h >> i) & 1]
                for i in range(len(points))]
    visited = set()
    checks = 0

    def descend(face, dim):
        nonlocal checks
        if face in visited:
            return None
        visited.add(face)
        if face.bit_count() == dim + 1 or not (face & qmask) or not (face & ~qmask):
            return None
        for i in indices(face):
            if pred[i] & face:
                continue
            restrictions = {h & face: slabs for h, slabs in avoiding[i]}
            for child in maximal_masks(restrictions):
                checks += 1
                assert child and child.bit_count() >= dim
                height = primitive_height(face, 1 << i, restrictions[child])
                if height > 1:
                    return {'face': list(indices(face)), 'facet': list(indices(child)),
                            'dimension': dim, 'height': height, 'apex': i}
                bad = descend(child, dim - 1)
                if bad:
                    return bad
        return None

    bad = descend((1 << len(points)) - 1, cells + 1)
    return {'d': d, 'n': n, 'point_order': 'all-pbw', 'visited_faces': len(visited),
            'primitive_height_checks': checks, 'first_nonunit': bad}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('d', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--order', choices=['baseline', 'p-empty-first', 'all-pbw'], default='baseline')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not 1 <= args.d < args.n:
        parser.error('expected 1 <= d < n; the width table has 2^(d*(n-d)) entries')
    answer = (all_pbw_orders(args.d, args.n) if args.order == 'all-pbw'
              else triangulate(args.d, args.n, args.order))
    print(json.dumps(answer), flush=True)
    if args.output:
        args.output.write_text(json.dumps(answer, indent=2) + '\n', encoding='utf8')
