"""Truncated initial ideals with repeated monomials and BSS notebook orders."""

import argparse
import json
import re
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "baseline"))

from graded_probe import chart, image, independent


def monomials_grevlex_ascending(degree, variable_count):
    if degree == 0:
        yield ()
        return
    if variable_count == 1:
        yield (0,) * degree
        return
    last_index = variable_count - 1
    for last_exponent in range(degree, -1, -1):
        prefix_degree = degree - last_exponent
        for prefix in monomials_grevlex_ascending(prefix_degree, last_index):
            yield prefix + (last_index,) * last_exponent


def bss_poset(n, d=3):
    if (d,n) == (3,6):
        example13 = (
            "p623 q623 p563 p463 p526 p163 q163 p456 p523 q523 "
            "p156 p426 p453 p146 p153 q153 p425 p126 q126 p145 "
            "p423 q423 p125 q125 p143 q143 p124 q124 p123 q123"
        )
        return [
            tuple(sorted(map(int, label[1:])))
            for label in example13.split()
            if label.startswith("p")
        ]

    notebook = ROOT / "sources" / "Theorem14verifications.ipynb"
    cells = json.loads(notebook.read_text(encoding="utf-8"))["cells"]
    assignment = re.compile(
        rf"poset{d}{n}\s*=\s*apply\s*\(\s*\{{(.*?)\}}\s*,\s*integerToListOfDigits\s*\)",
        re.DOTALL,
    )
    for cell in cells:
        source = "".join(cell.get("source", []))
        match = assignment.search(source)
        if match:
            return [tuple(map(int, token)) for token in re.findall(rf"\b\d{{{d}}}\b", match.group(1))]
    raise ValueError(f"The BSS notebook does not provide a poset order for ({d},{n}).")


def ordered_columns(n, order):
    columns = chart(n)
    if order == "generated":
        return columns
    if order != "bss-notebook":
        raise ValueError(f"Unsupported order: {order}")

    by_label = {}
    for column in columns:
        values = tuple(sorted(map(int, column.label[2:-1].split(", "))))
        by_label[(column.label[0], values)] = column

    result = []
    for subset in bss_poset(n):
        key = tuple(sorted(subset))
        result.append(by_label.pop(("p", key)))
        q_column = by_label.pop(("q", key), None)
        if q_column is not None:
            result.append(q_column)
    if by_label:
        missing = sorted(f"{kind}{subset}" for kind, subset in by_label)
        raise ValueError(f"BSS poset omitted chart coordinates: {missing[:5]}")
    return result


def run(n, max_degree, characteristic, order, reverse_variables):
    from sympy import isprime

    assert n >= 6 and 1 <= max_degree <= 7
    assert characteristic == 0 or isprime(characteristic)
    columns = ordered_columns(n, order)
    if reverse_variables:
        columns.reverse()
    print(
        f"graph=(3,{n}) variables={len(columns)} characteristic={characteristic} "
        f"max_degree={max_degree} order={order}",
        flush=True,
    )

    previous_graph, previous_toric = set(), set()
    for degree in range(1, max_degree + 1):
        pivots = defaultdict(dict)
        toric_fibres = set()
        current_graph, current_toric = set(), set()
        counts = {name: Counter() for name in ("G", "T")}
        first_nonsquarefree = {}
        difference = 0
        started = time.monotonic()

        degree_monomials = monomials_grevlex_ascending(degree, len(columns))
        for word in degree_monomials:
            factors = [columns[index] for index in word]
            immediate_factors = [word[:j] + word[j + 1 :] for j in range(degree)]
            graph_reducible = any(factor in previous_graph for factor in immediate_factors)
            toric_reducible = any(factor in previous_toric for factor in immediate_factors)
            multidegree = (
                sum(column.rows for column in factors),
                sum(column.cols for column in factors),
                sum(column.q for column in factors),
            )
            toric_key = (
                multidegree[2],
                sum(column.terms[0][0] for column in factors),
            )

            toric_leading = toric_reducible or toric_key in toric_fibres
            if not toric_leading:
                toric_fibres.add(toric_key)
            graph_leading = graph_reducible or not independent(
                image(factors), pivots[multidegree], characteristic
            )
            difference += graph_leading != toric_leading

            for name, leading, reducible, store in (
                ("G", graph_leading, graph_reducible, current_graph),
                ("T", toric_leading, toric_reducible, current_toric),
            ):
                if not leading:
                    continue
                if degree < max_degree:
                    store.add(word)
                counts[name]["all"] += 1
                if reducible:
                    continue
                counts[name]["minimal"] += 1
                if len(set(word)) != degree:
                    counts[name]["nonsquarefree"] += 1
                    first_nonsquarefree.setdefault(
                        name, [columns[index].label for index in word]
                    )

        for name, count in counts.items():
            print(
                f"{name} degree={degree} initial_monomials={count['all']} "
                f"new_minimal={count['minimal']} "
                f"nonsquarefree_minimal={count['nonsquarefree']}",
                flush=True,
            )
            if name in first_nonsquarefree:
                print(f"example={first_nonsquarefree[name]}", flush=True)
        print(
            f"degree={degree} symmetric_difference={difference} "
            f"seconds={time.monotonic() - started:.3f}",
            flush=True,
        )
        previous_graph, previous_toric = current_graph, current_toric


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--degree", type=int, default=3)
    parser.add_argument("--p", type=int, default=0)
    parser.add_argument(
        "--order", choices=("bss-notebook", "generated"), default="bss-notebook"
    )
    parser.add_argument("--reverse-variables", action="store_true")
    arguments = parser.parse_args()
    run(
        arguments.n,
        arguments.degree,
        arguments.p,
        arguments.order,
        arguments.reverse_variables,
    )
