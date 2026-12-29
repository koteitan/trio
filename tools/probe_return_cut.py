"""Compare matched calls with the left suffix cut at the first difference.

Run with nice -n 15 python3 -B -m tools.probe_return_cut.
The scan considers all offsets of all pairs of sibling suffixes, including
overlap. Counts include repeated comparisons. No rank filter is used.
"""
from collections import Counter
from itertools import combinations

from tools.probe_return_sibling import Ev2, samples
from tools.probe_return_tree import counted


def new_input(ev, y, end):
    return any(c >= end or any(k >= end for k in ev.children[c])
               for c in ev.children[y] if ev.M[c] == ev.bump(y))


def compare(m, ev, cuts, d, j, t, counts, examples):
    if m[d+t] <= m[j+t]:
        raise AssertionError(("order", m, d, j, t))

    def cut(n):
        if n == len(m):
            return ev
        if n not in cuts:
            cuts[n] = Ev2(m[:n])
        return cuts[n]

    before = cut(j+t)
    upper = cut(d+t+1)
    for s in range(t):
        x, y = d+s, j+s
        if ev.o(y) > upper.o(x) or ev.v(y) > upper.v(x):
            raise AssertionError(("comparison", m, d, j, t, s))
        counts["calls"] += 1
        if (m[y][2] and ev.v(y) > before.v(y) and new_input(ev, y, j+t)):
            counts["new input"] += 1
            examples.setdefault("new input", (m, x, y, t-s))
        cs = counted(ev, y)
        if not cs or ev.o(y) <= before.o(y) or ev.v(y) != upper.v(x):
            continue
        if counted(before, y) != cs:
            tag = "new counted"
        else:
            k = cs[-1]
            v = upper.v(k-j+d)
            if not ev.o(k)[1] or ev.v(k) == v:
                tag = "unchanged list"
            else:
                tag = "last subscript differs"
        counts[tag] += 1
        examples.setdefault(tag, (m, x, y, t-s))


def scan(matrices):
    counts, examples = Counter(), {}
    for m in sorted(matrices, key=lambda m: (len(m), m)):
        ev = Ev2(m)
        cuts = {}
        for children in ev.children:
            for d, j in combinations(children, 2):
                if m[d] != m[j]:
                    continue
                t = next((u for u in range(1, len(m)-j) if m[d+u] != m[j+u]), None)
                if t is None:
                    continue
                compare(m, ev, cuts, d, j, t, counts, examples)
    print(len(matrices), "matrices", dict(counts))
    for tag, example in examples.items():
        print(tag, example)


if __name__ == "__main__":
    scan(set(samples()) | set(samples(190, 45)))
