"""SibColU3 instances by class (2026-11-15).
 A1: w is upgraded and topped, and z = w - 1 is a leaf child of a bump child of u   (inflation: v(w) = v(z) <= o(z) <= ... <= v(u))
 A2: w is upgraded and topped, other
 B : w is not (upgraded and topped); then u is upgraded and topped
For B: Sw == Su, Sw a proper prefix of Su, other; E(w) = E(u) or <; upg(w-1); position of the end of T(w)."""
from common import *
import random
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def keep(key, info):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for p, u, w in pairs3(C, M):
        cnt['cases'] += 1
        ut = (u in C.e.upgs) and C.e.topped(u); wt = (w in C.e.upgs) and C.e.topped(w)
        z = w - 1
        Eu, Ew = E(C, u), E(C, w)
        if not le(Ew, Eu): cnt['VIOLATION'] += 1; keep('VIOLATION', (p, u, w))
        if wt:
            pz = C.e.par(0, z)
            a1 = (C.upg(z) == w and not C.ch(z) and pz is not None and M[pz] == C.e.bump(u) and C.e.par(0, pz) == u)
            cl = 'A1' if a1 else 'A2'
            cnt[cl] += 1; keep(cl, (p, u, w))
            if a1: cnt['A1 v(z)=v(w) %s' % (C.v(z) == C.v(w))] += 1
            if not a1:
                cnt['A2 u topped=%s upg(z)=w %s' % (C.e.topped(u), C.upg(z) == w)] += 1
        else:
            cnt['B'] += 1; keep('B', (p, u, w))
            if not ut: cnt['B but u not upg-topped !'] += 1
            Su = [M[k] for k in subt(M, u)]; Sw = [M[k] for k in subt(M, w)]
            sh = 'eq' if Su == Sw else ('prefix' if Su[:len(Sw)] == Sw else 'other')
            cnt['B shape %s' % sh] += 1; keep('B shape %s' % sh, (p, u, w))
            cnt['B E %s' % ('eq' if Eu == Ew else 'lt')] += 1
            cnt['B shape %s E %s' % (sh, 'eq' if Eu == Ew else 'lt')] += 1
            keep('B shape %s E %s' % (sh, 'eq' if Eu == Ew else 'lt'), (p, u, w))
            cnt['B w isUpg=%s topped=%s' % (w in C.e.upgs, C.e.topped(w))] += 1
            cnt['B upg(z)=%s' % ('w' if C.upg(z) == w else ('none' if C.upg(z) is None else 'anc'))] += 1
            cnt['B e2(p)=%d e1(u)-e1(p)=%d' % (M[p][2], M[u][1] - M[p][1])] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    names = sys.argv[1:]
    sets = [f for f in SETS if setname(f) in names] if names else small_sets()
    sets.sort(key=os.path.getsize)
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
            print(setname(f), tot['cases'], tot['A1'], tot['A2'], tot['B'], tot['VIOLATION'], flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
