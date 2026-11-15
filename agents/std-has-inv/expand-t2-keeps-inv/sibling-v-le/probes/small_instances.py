"""List the smallest SibColU3 instances with values (exploration)."""
from common import *
import random
def measure(m):
    M = list(map(tuple, m))
    if not M < SRO: return []
    C = Ctx(M)
    if not C.ok: return []
    out = []
    for p, u, w in pairs3(C, M):
        Su = [M[k] for k in subt(M, u)]; Sw = [M[k] for k in subt(M, w)]
        out.append((len(M), mstr(M), p, u, w, Su == Sw, C.upg(w - 1) == w))
    return out
if __name__ == '__main__':
    from multiprocessing import Pool
    names = sys.argv[1:]
    sets = [f for f in SETS if setname(f) in names]
    res = []
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            for o in pool.imap_unordered(measure, data, chunksize=500): res.extend(o)
    res.sort()
    print(len(res))
    seen = set()
    for r in res[:40]: print(r)
