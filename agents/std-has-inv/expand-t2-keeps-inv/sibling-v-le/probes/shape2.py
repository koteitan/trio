"""SibColU3 instances: how E(w) is dominated inside E(u) (exploration, 2026-11-15).
j = last bump child of u, k = last child of j, z = w - 1 (last column of the subtree of u).
Candidates: (I1) E(w) < E(u); (I2) E(w) <= o(k); (I3) every o(k') (k' child of a bump child of w) < o(k);
(I4) z in subtree of k; (I5) o(a) nondecreasing going up the path z -> k."""
from common import *
import random
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for p, u, w in pairs3(C, M):
        cnt['cases'] += 1
        Eu, Ew = E(C, u), E(C, w)
        note('I1 Ew<Eu', lt(Ew, Eu), (p, u, w))
        bu = [j for j in C.ch(u) if M[j] == C.e.bump(u)]
        topu = C.e.topped(u); upw = C.upg(w - 1) == w
        cnt['u topped=%s upg(w-1)=w %s' % (topu, upw)] += 1
        if not (topu and upw and bu): continue
        j = bu[-1]
        if not C.ch(j):
            cnt['last bump child of u is a leaf'] += 1; continue
        k = C.ch(j)[-1]; z = w - 1
        note('I4 z in T(k)', z in subt(M, k), (p, u, w))
        note('I2 Ew<=o(k)', le(Ew, C.o(k)), (p, u, w, k))
        okk = True
        for jw in C.ch(w):
            if M[jw] != C.e.bump(w): continue
            for kk in C.ch(jw):
                if not lt(C.o(kk), C.o(k)): okk = False
        note('I3 all o(k\')<o(k)', okk, (p, u, w, k))
        # path from z up to k
        a = z; mono = True; vmono = True
        while a != k:
            pa = C.e.par(0, a)
            if not le(C.o(a), C.o(pa)): mono = False
            a = pa
        note('I5 o nondecreasing up the path z->k', mono, (p, u, w, k))
        note('I6 o(z)<=o(k)', le(C.o(z), C.o(k)), (p, u, w, k))
        note('I7 v(z)<=o(k)', le(C.v(z), C.o(k)), (p, u, w, k))
        cnt['k==z %s' % (k == z)] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    names = sys.argv[1:]
    sets = [f for f in SETS if setname(f) in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
