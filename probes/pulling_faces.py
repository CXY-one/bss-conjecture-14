"""Exact face-lattice test for all interleaved PBW pulling orders, d=3.

Cells are (row, free column) in BSS coordinates, ordered SW-to-NE.
For each linear extension of the down-ideals, pull its blocks in increasing
order of inclusion and pull q before p inside a block. A face can start with
precisely the vertices with no predecessor in the face. Section 2 of
PART2_STRUCTURE_ZH.md proves the gcd formula used for relative lattice height.
"""

import argparse
import itertools
import json
from math import gcd
from pathlib import Path


def bits(indices):
    return sum(1 << i for i in indices)


def indices(mask):
    while mask:
        least = mask & -mask
        yield least.bit_length() - 1
        mask ^= least


def vertices(n):
    width = n - 3
    cells = [(i, j) for i in range(3) for j in range(width)]
    result = []
    for k in range(min(3, width) + 1):
        for rows in itertools.combinations(range(3), k):
            for cols in itertools.combinations(range(width), k):
                antichain = tuple(zip(rows, cols))
                support = bits(i * width + j for i, j in antichain)
                ideal = bits(index for index, (i, j) in enumerate(cells)
                             if any(i >= a and j <= b for a, b in antichain))
                label = list(range(1, 4))
                for i, j in antichain:
                    label[i] = j + 4
                for kind in (('q', 'p') if k <= 1 else ('p',)):
                    result.append((kind + str(tuple(label)), support, ideal, kind))
    return result


def maximal_masks(candidates):
    retained = []
    for mask in sorted(candidates, key=int.bit_count, reverse=True):
        if not any(mask & other == mask for other in retained):
            retained.append(mask)
    return retained


def facet_inequalities(points, cells):
    by_zeros = {}

    def add(name, values):
        zeros = bits(i for i, value in enumerate(values) if value == 0)
        by_zeros[zeros] = (name, tuple(bits(i for i, v in enumerate(values) if v == h)
                                      for h in range(1, max(values) + 1)))

    for kind in ('q', 'p'):
        add('opposite layer to ' + kind, [int(p[3] == kind) for p in points])
    for j in range(cells):
        add('coordinate ' + str(j), [(p[1] >> j) & 1 for p in points])
    supports = [p[1] for p in points if p[3] == 'p']
    for subset in range(1, 1 << cells):
        width = max((subset & a).bit_count() for a in supports)
        add('width subset ' + str(subset), [
            (width if kind == 'p' else 1) - (subset & support).bit_count()
            for _, support, _, kind in points])
    return {mask: by_zeros[mask] for mask in maximal_masks(by_zeros)}


def predecessors(points):
    return [bits(j for j, (_, _, other, other_kind) in enumerate(points)
                 if ((other != ideal and other & ideal == other)
                     or (other == ideal and other_kind == 'q' and kind == 'p')))
            for _, _, ideal, kind in points]


def check_nonunit_example(n, points, facets):
    # Section 3 of the proof gives a triangle in a 3-face at height two
    # from p_empty. This tests the checker with a deliberately different order.
    pair = (1 << 0) | (1 << (n - 3 + 1))
    face = bits(i for i, p in enumerate(points) if p[1] & ~pair == 0)
    triangle = bits(i for i, p in enumerate(points)
                    if (p[3] == 'p' and p[1] == pair)
                    or (p[3] == 'q' and p[1] & pair))
    origin = next(i for i, p in enumerate(points) if p[3] == 'p' and p[1] == 0)
    restrictions = {face & h: h for h in facets if face & h != face}
    assert triangle in maximal_masks(restrictions)
    _, heights = facets[restrictions[triangle]]
    assert heights[0] & face and heights[1] & (1 << origin)


def run(n):
    if n < 5:
        raise ValueError('use n >= 5')
    points = vertices(n)
    cells = 3 * (n - 3)
    dim = cells + 1
    global_facets = facet_inequalities(points, cells)
    check_nonunit_example(n, points, global_facets)
    pred = predecessors(points)
    faces = {(1 << len(points)) - 1}
    fvector = [0] * (dim + 1)
    bad_count = comparisons = face_covers = 0
    witness = None
    for k in range(dim, 0, -1):
        fvector[k] = len(faces)
        children = set()
        for face in faces:
            firsts = bits(i for i in indices(face) if not (pred[i] & face))
            restrictions = {face & h: h for h in global_facets if face & h != face}
            for child in maximal_masks(restrictions):
                if not child:
                    raise AssertionError('positive-dimensional face has a nonempty facet')
                children.add(child)
                face_covers += 1
                outside = firsts & ~child
                comparisons += outside.bit_count()
                if not outside:
                    continue
                supporting = restrictions[child]
                name, heights = global_facets[supporting]
                if len(heights) == 1:
                    continue
                relative_unit = 0
                for raw, vertices_at_height in enumerate(heights, 1):
                    if face & vertices_at_height:
                        relative_unit = gcd(relative_unit, raw)
                for raw, vertices_at_height in enumerate(heights, 1):
                    bad = outside & vertices_at_height
                    if not bad or raw == relative_unit:
                        continue
                    bad_count += bad.bit_count()
                    if witness is None:
                        witness = {'face': [points[i][0] for i in indices(face)],
                                   'facet': [points[i][0] for i in indices(child)],
                                   'pull': points[next(indices(bad))][0],
                                   'affine_dimension': k, 'supporting': name,
                                   'raw_height': raw, 'gcd': relative_unit}
                        print('counterexample', json.dumps(witness), flush=True)
        print(f'dim={k} count={len(faces)} children={len(children)}', flush=True)
        faces = children
    fvector[0] = len(faces)
    assert fvector[0] == len(points)
    assert fvector[-2] == len(global_facets)
    assert sum((-1) ** j * count for j, count in enumerate(fvector)) == 1
    if n == 6:
        assert fvector[:-1] == [30,236,901,2017,2873,2695,1672,670,163,21]
    return {'d': 3, 'n': n, 'order_family': 'PBW down-ideal extensions, q first in each block',
            'f_vector_proper_nonempty': fvector[:-1], 'faces_including_full': sum(fvector),
            'face_facet_pairs': face_covers, 'eligible_primitive_height_checks': comparisons,
            'nonunit_count': bad_count, 'first_counterexample': witness}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--n', required=True, type=int)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    result = run(args.n)
    args.output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result), flush=True)
