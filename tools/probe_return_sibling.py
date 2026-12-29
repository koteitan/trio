"""Check sibling comparisons on the same samples as probe_return_tree.

Run with nice -n 15 python3 -B -m tools.probe_return_sibling.
The tie candidates omit the ChgX and rank tests. NoCross is tested
without its change or shape restrictions. These are finite searches.
"""
from collections import Counter

from tools.probe_return_tree import Ev2, counted, samples


def neighbors(m, ev):
    for i, parent in enumerate(m):
        children = ev.children[i]
        for d, j in zip(children, children[1:]):
            if m[d] == m[j] and parent[1] < m[j][1] and m[j][2] == 1:
                yield i, d, j


def ties(m, ev, old):
    for i in range(len(m) - 1):
        children = counted(ev, i)
        for d, j in zip(children, children[1:]):
            if (m[d] == m[j] and j < len(m) - 1 and ev.v(d) == ev.v(j)
                    and counted(ev, j) and j in counted(old, i) and old.o(j) < ev.o(j)):
                yield i, d, j


def scan(matrices):
    counts = Counter()
    examples = {}
    for m in sorted(matrices, key=lambda a: (len(a), a)):
        ev, old = Ev2(m), Ev2(m[:-1])
        cuts = {}
        for name, pairs in (("twins", neighbors(m, ev)), ("ties", ties(m, ev, old))):
            for i, d, j in pairs:
                counts[name] += 1
                if name == "twins":
                    for label, found in (("cross", old.v(d) < ev.v(j)),
                                         ("fall", ev.v(d) < old.v(d)),
                                         ("wrong_order", ev.v(d) < ev.v(j))):
                        if found:
                            counts[label] += 1
                            examples.setdefault(label, (m, i, d, j))
                elif ev.o(d) < ev.o(j):
                    raise AssertionError(("tie", m, i, d, j))
                u = d + len(m) - j
                if m[d:u] != m[j:]:
                    counts[name + "_different"] += 1
                    continue
                counts[name + "_same"] += 1
                if u > j:
                    counts[name + "_overlap"] += 1
                if u not in cuts:
                    cuts[u] = Ev2(m[:u])
                cut = cuts[u]
                if (ev.o(j), ev.v(j)) != (cut.o(d), cut.v(d)):
                    raise AssertionError(("suffix", m, i, d, j))
    print(len(matrices), "matrices")
    for label in ("twins", "ties"):
        print(label, counts[label], "same", counts[label + "_same"],
              "including overlaps", counts[label + "_overlap"],
              "different", counts[label + "_different"])
    for label in ("cross", "fall", "wrong_order"):
        print(label, counts[label], examples.get(label, ""))


if __name__ == "__main__":
    scan(set(samples()) | set(samples(450, 50)))
