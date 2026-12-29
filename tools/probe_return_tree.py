"""Sample the outstanding comparisons in Inverse.VaultReturnTree.

Run from the project root with nice -n 15 python3 -m tools.probe_return_tree.
We omit the Ready, Earlier and ranking hypotheses. A residual is a candidate
for further analysis, not a counterexample to the Lean theorems.
"""
import ast
from collections import Counter
from pathlib import Path
import random
import re

from ebp2bms.inverse import Ev2, SRO, _locate, trio
from tools.ytosk_eval import ONE, Z, add, sf, sp, split, tstr


def samples(trials=115, width=35):
    """Short expansion prefixes, explicit regression cases, and longer random walks."""
    stack = [(SRO, 1, 0)]
    for _ in range(30000):
        if not stack:
            break
        matrix, n, k = stack.pop()
        child = tuple(trio.expand(matrix, n))
        prefix = child[:k+1]
        last = prefix[-1]
        if last != (0, 0, 0):
            stack.append((prefix, 2, k))
        if k and last in ((0, 0, 0), (1, 0, 0)):
            continue
        if k < 8:
            stack.append((matrix, n*2 if k+1 == len(child) else n, k+1))
        if k >= 2:
            yield prefix

    sources = Path(__file__).resolve().parents[1] / "Ytosk/lean/Ytosk"
    pattern = re.compile(r":\s*Mat\s*:=\s*(\[\s*\(\s*0\s*,\s*0\s*,\s*0\s*\)[\d,\s()]*\])")
    for path in sources.glob("*.lean"):
        for block in pattern.findall(path.read_text()):
            m = tuple(ast.literal_eval(block))
            if not 3 <= len(m) <= 55 or m >= SRO:
                continue
            try:
                _locate(m, lambda t: t, len(m)+1, None)
            except (OverflowError, ValueError):
                continue
            for j in range(3, len(m)+1):
                yield m[:j]
            yield tuple(trio.expand(m, 2))

    rng = random.Random(5097)
    for _ in range(trials):
        m = SRO
        for _ in range(30):
            m = tuple(trio.expand(m, rng.choice([2, 2, 3, 4, 5, 6, 8])))
            if not m:
                break
            if len(m) > width:
                m = m[:rng.randint(width//2, width)]
            if len(m) > 6:
                yield m
            if rng.random() < 0.23:
                m = m[:rng.randint(1, len(m))]


def counted(e, i):
    return [c for c in e.children[i] if e.M[c] != e.bump(i)
            and not (c in e.upgs and e.topped(c))]


def reentries(e, i, j):
    """Guard and the two allowed positions of q in Reentry."""
    level = e.M[i][1]
    for q in e.children[i]:
        if q < j or e.M[q][1] <= level:
            continue
        stack = [q]
        while stack:
            d = stack.pop()
            for k in e.children[d]:
                if e.M[k][1] <= level:
                    if q == j or d != q:
                        yield k
                elif q == j or (d == q and e.M[k] == e.bump(q)):
                    stack.append(k)


def matched(e, i, k):
    m = e.M
    if m[i][1] != 0:
        return False
    end = k + 1
    while end < len(m) and m[end][0] > m[k][0]:
        end += 1
    for a in range(end-k):
        x, y = m[i+a], m[k+a]
        if x[1:] != y[1:] or x[0]-m[i][0] != y[0]-m[k][0]:
            return False
    return end == len(m) or e.v(end-1) == Ev2(m[:end]).v(end-1)


def classify(e, i, j, k, before):
    if not counted(e, k):
        return "leaf"
    w, y, s = e.o(k)[1], e.o(j)[1], e.v(j)
    if w <= e.o(j) or w <= y:
        return "raised_bounds"
    total = Z
    for c in before:
        total = sf(add(total, e.o(c)))
    b = sp(e.v(i), Z, total)[1]
    if w <= add(b, (s, Z, Z)):
        return "omega"
    if matched(e, i, k):
        return "matched"
    if smaller_after(b, s, y, w):
        return "smaller_after"
    high, low = split(y, (add(s, ONE), Z, Z))
    if b < y and low and smaller_after(high, s, y, w):
        return "after_rewrite"
    return "remaining"


def smaller_after(b, s, y, w):
    while b and w and b[:2] == w[:2]:
        b, w = b[2], w[2]
    return not b and bool(w) and w[0] == s and w[1] < y


def scan(matrices):
    counts = Counter()
    for m in matrices:
        e, old = Ev2(m), Ev2(m[:-1])
        for i in range(len(m)-1):
            children = counted(old, i)
            if not children:
                continue
            j = children[-1]
            if e.v(i) >= e.v(j) or old.o(j) >= e.o(j):
                continue
            for k in reentries(e, i, j):
                if e.v(k) != e.v(i):
                    continue
                case = classify(e, i, j, k, children[:-1])
                if case == "remaining" and not counts[case]:
                    print("First residual", m, (i, j, k), tstr(e.o(k)), tstr(old.o(i)))
                counts[case] += 1
                if e.o(k) > old.o(i):
                    raise AssertionError((m, i, j, k, tstr(e.o(k)), tstr(old.o(i))))
    print(len(matrices), "matrices,", sum(counts.values()), "comparisons", dict(counts))


if __name__ == "__main__":
    first = set(samples())
    extra = set(samples(400, 45)) - first
    for batch in (first, extra):
        scan(sorted(batch, key=lambda m: (len(m), m)))
