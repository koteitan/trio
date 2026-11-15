"""Term tools for the lower-bound frame lemmas (2026-11-15)."""
import sys, functools
for p in ['/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/wf/WfCofL',
          '/home/koteitan/proofs/trio/tmp/wf/WfCof']:
    sys.path.insert(0, p)
sys.setrecursionlimit(100000)
import ytosk_eval as Y
from lhd_exact import lt, le, Z, comps
import probe as PL
ONE = (Z, Z, Z)
fsD = PL.fsD
def isOT(t):
    if t == Z: return True
    a, b, c = t
    if not (isOT(a) and isOT(b) and isOT(c)): return False
    if c != Z and not le((c[0], c[1], Z), (a, b, Z)): return False
    return all(lt(g, b) for g in comps(a, b))
isOT = functools.lru_cache(maxsize=1 << 20)(isOT)
def size(t): return 0 if t == Z else 1 + size(t[0]) + size(t[1]) + size(t[2])
def last(t):
    while t and t[2]: t = t[2]
    return t
def isSucc(t): return t != Z and last(t) == ONE
def count(t):
    # Lean FS.count: the number of summands
    n = 0
    while t != Z:
        n += 1; t = t[2]
    return n
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def single(t): return t != Z and t[2] == Z
def spArg(v, pre, c): return Y.sp(v, pre, c)[1]
omega = Y.omega
def pathOK(eta, t):
    if t == Z: return False
    if t[2] != Z: return pathOK(eta, t[2])
    a, b, _ = t
    if b == Z:
        if a == Z: return False
        if isSucc(a): return eta != Z
        return pathOK(eta, a)
    if isSucc(b): return count(eta) >= 1
    return pathOK(eta, b)
def gen(N):
    terms = {0: [Z]}; allt = [Z]
    for n in range(1, N + 1):
        out = []
        for i in range(n):
            for j in range(n - i):
                k = n - 1 - i - j
                for a in terms[i]:
                    for b in terms[j]:
                        for c in terms[k]:
                            t = (a, b, c)
                            if isOT(t): out.append(t)
        terms[n] = out; allt += out
    return terms, allt
tstr = Y.tstr
if __name__ == '__main__':
    N = int(sys.argv[1])
    terms, allt = gen(N)
    for n in range(N + 1): print(n, len(terms[n]))
