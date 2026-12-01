"""All degree <=4 monomials, ascending GRevLex, with exact Q rank by margins.

Words are stored in descending monomial order by colex rank. Within each
(row sums,column sums,q count) block, products have homogeneous images.
The base-8 exponent encoding is injective up to degree 7 and its maximum
for a minor is the diagonal (compare the last row first). A block of
candidate words with distinct diagonal terms is already independent.
Remaining blocks use sparse integer row operations preserving Q-rank.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import comb, gcd
from pathlib import Path
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def columns(d, n):
    result = []
    width = n - d
    grid = list((i, j) for i in range(d) for j in range(width))
    for k in range(d + 1):
        for r in combinations(range(d), k):
            for c in combinations(range(width), k):
                diag = tuple(zip(r, c))
                pbw = tuple(
                    c[r.index(i)] + d + 1 if i in r else i + 1 for i in range(d)
                )
                rank = sum(any(i >= a and j <= b for a, b in diag) for i, j in grid)
                down = sum(
                    1 << (i * width + j)
                    for i, j in grid
                    if any(i >= a and j <= b for a, b in diag)
                )
                terms = []
                for perm in permutations(c):
                    sign = (-1) ** sum(a > b for a, b in combinations(perm, 2))
                    terms.append(
                        (sum(1 << (3 * (i * width + j)) for i, j in zip(r, perm)), sign)
                    )
                assert terms[0][0] == max(key for key, _ in terms)
                margins = sum(1 << (3 * i) for i in r) + sum(
                    1 << (3 * (d + j)) for j in c
                )
                for q in range(2 if k <= 1 else 1):
                    result.append(
                        (
                            (rank, pbw, -q),
                            (
                                ("pq"[q], pbw),
                                tuple(terms),
                                margins + (q << (3 * n)),
                                q,
                                down,
                            ),
                        )
                    )
    return [col for _, col in sorted(result, reverse=True)]


def next_words(prev, n, degree):
    words = np.empty((comb(n + degree - 1, degree), degree), np.uint8)
    offset = 0
    for i in range(n):
        size = comb(i + degree - 1, degree - 1)
        words[offset : offset + size, :-1] = prev[:size]
        words[offset : offset + size, -1] = i
        offset += size
    return words


def inherited(words, prev):
    degree = words.shape[1]
    result = np.zeros(len(words), np.bool_)
    if degree == 1:
        return result
    max_index = int(words[-1, -1])
    lookup = np.array(
        [[comb(i + j, j + 1) for i in range(max_index + 1)] for j in range(degree - 1)],
        np.int32,
    )
    for skip in range(degree):
        rank = np.zeros(len(words), np.int32)
        for j in range(degree - 1):
            rank += lookup[j, words[:, j + (j >= skip)]]
        result |= prev[rank]
    return result


def row_engine(data):
    @lru_cache(maxsize=4096)
    def expand(word):
        if not word:
            return {0: 1}
        prod = defaultdict(int)
        for mon, coef in expand(word[:-1]).items():
            for exp, sgn in data[word[-1]][1]:
                prod[mon + exp] += coef * sgn
        return {k: v for k, v in prod.items() if v}

    def insert(word, diagonal, pivots):
        if diagonal not in pivots:
            pivots[diagonal] = word
            return True
        row = expand(word).copy()
        while row:
            mon = max(row)
            if mon not in pivots:
                pivots[mon] = row
                return True
            pivot = pivots[mon]
            if isinstance(pivot, tuple):
                pivot = expand(pivot)
                pivots[mon] = pivot
            a, b = pivot[mon], row[mon]
            g = gcd(a, b)
            a, b = a // g, b // g
            if a != 1:
                row = {k: v * a for k, v in row.items()}
            for k, v in pivot.items():
                new = row.get(k, 0) - b * v
                if new:
                    row[k] = new
                else:
                    row.pop(k, None)
        return False

    return insert


def grouped_scan(words, data, graph_reducible, weighted=False):
    length = len(words)
    toric = np.ones(length, np.bool_)
    graph = graph_reducible.copy()
    keys = []
    for values, dtype in (
        ([col[1][0][0] for col in data], np.uint64),
        ([col[2] for col in data], np.uint64),
        ([col[3] for col in data], np.uint8),
    ):
        total = np.zeros(length, dtype)
        lookup = np.array(values, dtype)
        for factor in words.T:
            total += lookup[factor]
        keys.append(total)
    diag, margins, q = keys
    if weighted:
        d = len(data[0][0][1])
        by_variable = np.array(
            [
                sum((i + 1) * (j - d) for i, j in enumerate(col[0][1]) if j > d)
                for col in data
            ],
            np.int16,
        )
        weight = np.zeros(length, np.int16)
        for factor in words.T:
            weight += by_variable[factor]
    insert = row_engine(data)
    for grade in range(words.shape[1] + 1):
        # Greatest colex index = smallest monomial in a diagonal fibre.
        ix = np.flatnonzero(q == grade)[::-1]
        sorted_ix = ix[np.argsort(diag[ix], kind="stable")]
        sequence = diag[sorted_ix]
        first = np.r_[True, sequence[1:] != sequence[:-1]]
        toric[sorted_ix[first]] = False
        cand = sorted_ix[~graph_reducible[sorted_ix]]
        v = diag[cand]
        duplicate = np.flatnonzero(v[1:] == v[:-1])
        if not len(duplicate):
            continue
        conflict = np.unique(margins[cand[duplicate]])
        targets = cand[np.isin(margins[cand], conflict, kind="sort")]
        order = (
            (-targets, weight[targets], margins[targets])
            if weighted
            else (-targets, margins[targets])
        )
        targets = targets[np.lexsort(order)]
        last = None
        for i in targets:
            margin = int(margins[i])
            if margin != last:
                last = margin
                pivots = {}
            word = tuple(map(int, words[i]))
            if not insert(word, int(diag[i]), pivots):
                graph[i] = True
    return graph, toric


def classify(data, word):
    variables = [data[int(i)] for i in word]
    incomparable = sum(
        1 for a, b in combinations(variables, 2) if a[4] & b[4] not in (a[4], b[4])
    )
    return "q%d-incomp%d" % (sum(v[3] for v in variables), incomparable)


def main(d, n, bound, weighted=False, extend_published=False):
    if (d, n) not in ((3, 10), (4, 9)) or not 1 <= bound <= 4:
        raise ValueError("supported inputs: (3,10),(4,9), degrees 1..4")
    data = columns(d, n)
    description = "decreasing (size of PBW grid down-ideal, PBW tuple, -q); p before q"
    if extend_published:
        from graded_probe_exact import bss_poset

        old = bss_poset(n - 1, d)
        index = {label: i for i, label in enumerate(old)}
        # A stable sort keeps the baseline order for all new labels of equal rank.
        data.sort(key=lambda c: (-c[4].bit_count(), index.get(tuple(sorted(c[0][1])), len(old))))
        old_labels = [tuple(sorted(c[0][1])) for c in data if c[0][0] == 'p' and n not in c[0][1]]
        assert old_labels == old
        description = (f"descending downset size; within each size retain published ({d},{n-1}) "
                       "labels first in their published order, then new labels in baseline order; p before q")
    folder = ROOT / "results"
    folder.mkdir(exist_ok=True)
    suffix = "_weighted" if weighted else ""
    if extend_published:
        suffix += "_extends_published"
    out = folder / f"slices_{d}_{n}{suffix}.json"
    order = (
        "diagonal weight of x_ij = i*(j-d), then M2 GRevLex"
        if weighted
        else "M2 GRevLex"
    )
    results = {
        "base_field": "Q",
        "variable_order": description,
        "order": order,
        "labels": [x[0] for x in data],
        "degrees": [],
    }
    words = np.empty((1, 0), np.uint8)
    graph = toric = np.zeros(1, np.bool_)
    for degree in range(1, bound + 1):
        start = time.monotonic()
        words = next_words(words, len(data), degree)
        gprev, tprev = inherited(words, graph), inherited(words, toric)
        graph, toric = grouped_scan(words, data, gprev, weighted)
        assert np.all(toric[tprev])
        entry = {
            "degree": degree,
            "monomials": len(words),
            "symmetric_difference": int(np.count_nonzero(graph != toric)),
        }
        for name, initial, old in [("G", graph, gprev), ("T", toric, tprev)]:
            minimal = words[initial & ~old]
            bad = [list(map(int, w)) for w in minimal if len(set(w)) != degree]
            entry[name] = {
                "initial": int(initial.sum()),
                "minimal": len(minimal),
                "nonsquarefree": bad,
                "distribution": dict(
                    sorted(Counter(classify(data, w) for w in minimal).items())
                ),
                "minimal_words": minimal.tolist(),
            }
        results["degrees"].append(entry)
        with out.open("w", encoding="utf-8") as f:
            json.dump(results, f, separators=(",", ":"))
        print(
            (d, n, degree),
            "N",
            len(words),
            "difference",
            entry["symmetric_difference"],
            [
                (
                    name,
                    entry[name]["initial"],
                    entry[name]["minimal"],
                    len(entry[name]["nonsquarefree"]),
                )
                for name in ("G", "T")
            ],
            f"{time.monotonic() - start:.2f}s",
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--degree", type=int, default=4)
    parser.add_argument("--extend-published", action="store_true")
    parser.add_argument(
        "--diagonal-weight",
        action="store_true",
        help="compare by PBW diagonal weight first and break ties by baseline GRevLex",
    )
    args = parser.parse_args()
    main(args.d, args.n, args.degree, args.diagonal_weight, args.extend_published)
