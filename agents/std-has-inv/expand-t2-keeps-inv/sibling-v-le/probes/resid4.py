"""The residual SibColU4 (SibColU3 outside the inflation case): structure (2026-11-15).
 R1: upg(w-1) != w   (then u is upgraded from u-1 and topped, w is counted)
 R2: upg(w-1) == w and u is not topped (then w is upgraded and topped)
BP(i) = the columns of the subtrees of the bump children of i (the part of T(i) that E(i) reads)."""
from common import *
import random
def pairs4(C, M):
    for p, u, w in pairs3(C, M):
        if C.upg(w - 1) == w and C.e.topped(u): continue
        yield p, u, w
def bp(C, M, i):
    out = []
    for j in C.ch(i):
        if M[j] == C.e.bump(i): out += subt(M, j)
    return out
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def keep(key, info):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for p, u, w in pairs4(C, M):
        cnt['cases'] += 1
        cl = 'R2' if C.upg(w - 1) == w else 'R1'
        cnt[cl] += 1
        Eu, Ew = E(C, u), E(C, w)
        if not le(Ew, Eu): cnt['VIOLATION'] += 1; keep('VIOLATION', (p, u, w))
        Bu = bp(C, M, u); Bw = bp(C, M, w)
        cu = [M[k] for k in Bu]; cw = [M[k] for k in Bw]
        if cu == cw: sh = 'BPeq'
        elif cu[:len(cw)] == cw: sh = 'BPw<prefix'
        elif cw[:len(cu)] == cu: sh = 'BPu<prefix!'
        else:
            d = next(i for i in range(min(len(cu), len(cw))) if cu[i] != cw[i])
            sh = 'BPdiff(%s)' % ('w<u' if cw[d] < cu[d] else 'w>u!')
        ee = 'Eeq' if Eu == Ew else 'Elt'
        key = '%s %s %s' % (cl, sh, ee)
        cnt[key] += 1; keep(key, (p, u, w))
        # the column after T(w), and after BP(w)
        Tw = subt(M, w); nx = Tw[-1] + 1
        nxt = 'end' if nx >= len(M) else ('same' if M[nx] == M[w] else 'other')
        lastBw = Bw[-1]
        cnt['%s %s %s | after T(w): %s; BP(w) ends T(w): %s; upg(last of BP(w))=%s; upg(last of BP(u))=%s' % (
            cl, sh, ee, nxt, lastBw == Tw[-1],
            'none' if C.upg(lastBw) is None else ('next' if C.upg(lastBw) == lastBw + 1 else 'anc'),
            'none' if C.upg(Bu[-1]) is None else ('next' if C.upg(Bu[-1]) == Bu[-1] + 1 else 'anc'))] += 1
        if cl == 'R1':
            cnt['R1 e2(p)=%d P1(u)=p %s' % (M[p][2], C.e.par(1, u) == p)] += 1
            cnt['R1 T(u)==[u]+BP(u) %s' % (subt(M, u) == [u] + Bu)] += 1
            # positionwise equality of values on the common prefix of the bump parts
            n = 0
            while n < min(len(cu), len(cw)) and cu[n] == cw[n]: n += 1
            same = all(C.o(Bu[i]) == C.o(Bw[i]) and C.v(Bu[i]) == C.v(Bw[i]) for i in range(n))
            cnt['R1 %s values equal on the common prefix of BP: %s' % (sh, same)] += 1
            if not same: keep('R1 %s values differ on common prefix' % sh, (p, u, w))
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
            print(setname(f), tot['cases'], tot['R1'], tot['R2'], tot['VIOLATION'], flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
