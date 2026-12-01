"""Reconstruct a Q relation with each known head using its own multidegree.

Greedy row reduction of all standard monomials smaller than the chosen head
recovers the relation coefficient vector from the minor parametrization. This
is independent of how the head list was obtained. The assertion that the
provided head list is complete is checked separately by a GB computation.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import prod
from pathlib import Path
import argparse, sys, time
from flint import fmpq
from verify_basis import chart_labels, grevlex


def recover(source, output, d, n, kind):
    rows = source.read_text().splitlines()
    header = rows[0].split()
    labels = chart_labels(header, d, n)
    heads = [tuple(sorted(int(x) - 1 for x in line.split())) for line in rows[1:]]
    if any(len(word) > 7 for word in heads):
        raise ValueError("this margin encoding supports reconstruction through degree seven")
    grid = {
        (i, j): 1 << (4 * (n - d) * (i - 1) + 4 * (j - d - 1))
        for i in range(1, d + 1)
        for j in range(d + 1, n + 1)
    }
    margin = [sum(1 << (4 * (i - 1)) for i in r + c) for _, r, c in labels]
    head_set = set(heads)
    allowed = {x for x in combinations(range(len(labels)), 2) if x not in head_set}

    def divisible(w):
        return any(
            z in head_set for k in range(3, len(w) + 1) for z in combinations(w, k)
        )

    @lru_cache(maxsize=8192)
    def images(word):
        if not word:
            return {0: 1}
        index = word[-1]
        role, r, c = labels[index]
        acc = defaultdict(int)
        for perm in [c] if kind == "T" else permutations(c):
            coefficient = (-1) ** sum(a > b for a, b in combinations(perm, 2))
            x = sum(grid[i, j] for i, j in zip(r, perm))
            for mon, v in images(word[:-1]).items():
                acc[mon + x] += coefficient * v
        return {k: v for k, v in acc.items() if v}

    # Each bit is the high guard bit of a base-16 digit. Under degree <=7,
    # subtractions cannot carry across digits when the guard bit is set.
    guard = sum(8 << (4 * j) for j in range(n))

    def fits(smaller, bigger):
        return ((guard + bigger - smaller) & guard) == guard

    def digits(x, coord):
        return [(x >> (4 * (i - 1))) % 16 for i in coord]

    def normal_stream(full, ps, qs):
        candidates = [i for i in range(len(labels)) if fits(margin[i], full)]
        q_index = {
            ((r[0], c[0]) if r else (0, 0)): i
            for i in candidates
            for role, r, c in [labels[i]]
            if role == "q"
        }
        ps_idx = [i for i in candidates if labels[i][0] == "p"]

        def rec(start, rem, slots, word):
            if slots:
                for loc in range(start, len(ps_idx)):
                    v = ps_idx[loc]
                    if not fits(margin[v], rem):
                        continue
                    if any(u != v and (u, v) not in allowed for u in word):
                        continue
                    yield from rec(loc, rem - margin[v], slots - 1, word + (v,))
                return
            row = digits(rem, range(1, d + 1))
            col = digits(rem, range(d + 1, n + 1))
            used = sum(row)
            if used > qs:
                return
            r = tuple(i + 1 for i, z in enumerate(row) for _ in range(z))
            c = tuple(i + d + 1 for i, z in enumerate(col) for _ in range(z))
            for perm in set(permutations(c)):
                q = tuple(
                    sorted(
                        [q_index[i, j] for i, j in zip(r, perm)]
                        + [q_index[0, 0]] * (qs - used)
                    )
                )
                # row repetition produces duplicate assignments; filter via canonical column order in each row.
                if any(
                    r[i] == r[i + 1] and perm[i] > perm[i + 1]
                    for i in range(len(r) - 1)
                ):
                    continue
                if any((min(u, v), max(u, v)) not in allowed for u in word for v in q):
                    continue
                w = tuple(sorted(word + q))
                if not divisible(w):
                    yield w

        return rec(0, full, ps, ())

    buckets = defaultdict(list)
    for w in heads:
        buckets[
            (
                sum(margin[i] for i in w),
                sum(labels[i][0] == "p" for i in w),
                sum(labels[i][0] == "q" for i in w),
            )
        ].append(w)

    def add(row, vectors, coeff):
        for key, val in vectors.items():
            x = row.get(key, 0) + coeff * val
            if x:
                row[key] = x
            else:
                row.pop(key, None)

    count = 0
    start = time.monotonic()
    with output.open("w") as out:
        print(" ".join(header), file=out)
        for (full, ps, qs), required in sorted(
            buckets.items(), key=lambda t: len(t[1][0])
        ):
            cut = min(map(grevlex, required))
            normals = [w for w in normal_stream(full, ps, qs) if grevlex(w) > cut]
            candidates = sorted(normals + required, key=grevlex, reverse=True)
            pivots = {}
            for w in candidates:
                im = images(w).copy()
                payload = {w: 1}
                while im:
                    mon = max(im)
                    if mon not in pivots:
                        break
                    pm, pv = pivots[mon]
                    fac = -fmpq(im[mon]) / pm[mon]
                    add(im, pm, fac)
                    add(payload, pv, fac)
                if w in head_set:
                    if im:
                        raise ValueError(
                            f"cannot reconstruct head {w} at block {(ps, qs, full)}"
                        )
                    print(
                        ";".join(
                            f"{v} " + ",".join(str(i + 1) for i in z)
                            for z, v in payload.items()
                        ),
                        file=out,
                    )
                    count += 1
                else:
                    if not im:
                        raise ValueError(f"dependent standard monomial {w}")
                    pivots[max(im)] = (im, payload)
            if count // 200 != (count - len(required)) // 200:
                print(count, round(time.monotonic() - start, 1), flush=True)
    print("reconstructed", count, "in", time.monotonic() - start, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    tags = args.source.stem.split("_")
    recover(args.source, args.output, int(tags[0]), int(tags[1]), tags[-1])
