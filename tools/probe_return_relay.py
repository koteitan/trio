"""Check the grandchild bounds from VaultReturnRelay on standard samples.

Run with nice -n 15 python3 -B -m tools.probe_return_relay.
The scan omits the ChgX and rank hypotheses. Counts refer to comparisons.
"""
from collections import Counter
from functools import reduce

from tools.probe_return_blocks import blocks, compare
from tools.probe_return_sibling import Ev2, neighbors, samples
from tools.ytosk_eval import ONE, Z, add, omega


def high(ev, d):
    return [k for c in ev.children[d] if ev.M[c] == ev.bump(d)
            for k in ev.children[c] if ev.M[k][1] >= ev.M[d][1]]


def weight(rows):
    powers = (omega(reduce(add, row, Z)) for row in rows)
    return omega(reduce(add, powers, ONE))


def scan(matrices):
    counts = Counter()
    examples = {}
    for m in sorted(matrices, key=lambda m: (len(m), m)):
        ev, old = Ev2(m), Ev2(m[:-1])
        for i, d, j in neighbors(m, ev):
            if (j >= len(m)-1 or ev.v(j) <= old.v(j)
                    or m[d:d+len(m)-j] == m[j:]):
                continue
            a, b = blocks(old, d), blocks(ev, j)
            left, right = high(ev, d), high(ev, j)
            bound = (old.v(j), Z, Z)
            if weight(b) > bound or (right and not left):
                raise AssertionError((m, i, d, j, left, right))
            if left:
                if left != [j-1] or old._upg[j-1] != j or weight(a) < bound:
                    raise AssertionError((m, i, d, j, left, right))
                tag = "both high" if right else "left high"
            elif not any(b):
                if not any(a):
                    raise AssertionError((m, i, d, j, a, b))
                tag = "flat right"
            elif m[d+2][1] > m[j+2][1]:
                if not all(a[0][0] > x for row in b for x in row):
                    raise AssertionError((m, i, d, j, a, b))
                tag = "middle drop"
            else:
                if m[d:d+3] != m[j:j+3] or j+3 >= len(m):
                    raise AssertionError((m, i, d, j))
                tag = "residual " + compare(a, b)
                examples.setdefault(tag, (m, i, d, j, list(map(len, a)), list(map(len, b))))
            counts[tag] += 1
    print(len(matrices), "matrices")
    print(sum(counts.values()), "comparisons", dict(counts))
    for tag, example in examples.items():
        print(tag, example)


if __name__ == "__main__":
    scan(set(samples()) | set(samples(450, 50)))
