"""Test Ranked.Dominates for all adjacent siblings from the Twins test.

Run with nice -n 15 python3 -B -m tools.probe_return_blocks.
Empty bump rows matter. Children of a bump need not be counted.
"""
from collections import Counter

from tools.probe_return_sibling import Ev2, neighbors, samples


def blocks(ev, j):
    return [tuple(ev.o(k) for k in ev.children[c])
            for c in ev.children[j] if ev.M[c] == ev.bump(j)]


def unmatched(left, right):
    n = 0
    while n < min(len(left), len(right)) and left[n] == right[n]:
        n += 1
    return left[n:], right[n:]


def leads(left, right):
    a, b = unmatched(left, right)
    return bool(a) and all(a[0] > term for term in b)


def compare(left, right):
    a, b = unmatched(left, right)
    if not b:
        return "prefix" if a else "equal"
    if not a or not all(leads(a[0], row) for row in b):
        return "unresolved"
    return "nonempty" if any(b) else "empty"


def scan(matrices):
    counts = Counter()
    increased = Counter()
    examples = {}
    for m in sorted(matrices, key=lambda m: (len(m), m)):
        ev, old = Ev2(m), Ev2(m[:-1])
        for i, d, j in neighbors(m, ev):
            tag = compare(blocks(old, d), blocks(ev, j))
            counts[tag] += 1
            if (j < len(m)-1 and ev.v(j) > old.v(j)
                    and m[d:d+len(m)-j] != m[j:]):
                increased[tag] += 1
            if tag == "unresolved":
                examples.setdefault(tag, (m, i, d, j))
            if ev.v(j) > old.v(d):
                raise AssertionError((m, i, d, j))
    print(len(matrices), "matrices")
    print("neighbors", sum(counts.values()), dict(counts))
    print("increased on different suffix", sum(increased.values()), dict(increased))
    for tag, example in examples.items():
        print(tag, example)


if __name__ == "__main__":
    scan(set(samples()) | set(samples(450, 50)))
