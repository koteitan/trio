"""Probe the comparison criterion in Inverse.VaultReturnDiff.

Run from the project root with nice -n 15 python3 -B -m tools.probe_return_diff.
The sibling test covers every pair of adjacent counted children with equal
columns and subscripts. The return test omits the Lean evaluation rank
and the earlier reductions in VaultReturnTree. A failure of the criterion
alone need not be a failure of the underlying inequality.
"""
from collections import Counter

from tools.probe_return_tree import Ev2, counted, samples, reentries
from tools.probe_return_sibling import ties
from tools.ytosk_eval import Z, add, sf, sp


def compare(a, left, right):
    """Compare argument lists by the common prefix and first unequal term."""
    n = 0
    common = Z
    while n < min(len(left), len(right)) and left[n] == right[n]:
        common = sf(add(common, left[n]))
        n += 1
    if n == len(right):
        return "prefix"
    if n == len(left):
        return "short"
    bound = left[n]
    if bound < right[n]:
        return "larger"
    b = sp(a, Z, common)[1]
    upper = sp(a, b, bound)[1]
    uses_step = False
    for s, y, rest in right[n:]:
        if rest:
            raise AssertionError("non-principal child")
        if a <= s and b < y:
            if bound <= y:
                uses_step = True
            if s < bound[0] and upper <= y:
                return "rewrite"
    if uses_step:
        return "step"
    return "split" if n == 0 else "after_prefix"


def outputs(ev, i):
    return [ev.o(c) for c in counted(ev, i)]


def scan(matrices):
    counts = Counter()
    examples = {}
    for m in sorted(matrices, key=lambda m: (len(m), m)):
        e, old = Ev2(m), Ev2(m[:-1])
        different = {(i, d, j) for i, d, j in ties(m, e, old)
                     if m[d:d+len(m)-j] != m[j:]}
        for i in range(len(m)-1):
            cs = counted(e, i)
            for d, j in zip(cs, cs[1:]):
                if m[d] != m[j] or e.v(d) != e.v(j):
                    continue
                case = compare(e.v(j), outputs(e, d), outputs(e, j))
                counts["siblings", case] += 1
                if (i, d, j) in different:
                    counts["different", case] += 1
                if case in ("short", "larger", "rewrite"):
                    examples.setdefault(("siblings", case), (m, i, d, j))
                if e.o(j) > e.o(d):
                    raise AssertionError(("siblings", m, i, d, j))
            previous = counted(old, i)
            if not previous:
                continue
            j = previous[-1]
            if e.v(i) >= e.v(j) or old.o(j) >= e.o(j):
                continue
            for k in reentries(e, i, j):
                if e.v(k) != e.v(i):
                    continue
                case = compare(e.v(i), outputs(old, i), outputs(e, k))
                counts["returns", case] += 1
                if case in ("short", "larger", "rewrite"):
                    examples.setdefault(("returns", case), (m, i, j, k))
                if e.o(k) > old.o(i):
                    raise AssertionError(("returns", m, i, j, k))
    print(len(matrices), "matrices")
    for label in ("siblings", "different", "returns"):
        result = {c: n for (tag, c), n in counts.items() if tag == label}
        print(label, sum(result.values()), result)
    for tag, example in examples.items():
        print(tag, example)


if __name__ == "__main__":
    scan(set(samples()) | set(samples(450, 50)))
