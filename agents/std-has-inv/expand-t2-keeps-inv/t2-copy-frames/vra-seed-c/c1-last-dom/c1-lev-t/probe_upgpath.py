"""c1-arg-chain (2026-12-11): a structural form of case (a') without D.  Over every column b of every standard matrix
below SRO with row 2 equal to 0, upg(b) = b + 1 and m = P_1(b) != P_0(b): does the row-0 path m -> e1 -> ... -> b take
a step to an uncounted child (B: a bump child, U: another uncounted child; C: a counted child)?  Keyed by the step
pattern, row 2 of e1, whether col(e1) = col(b + 1), and whether e1 is the last counted child of m.
usage: nice -n 15 python3 probe_upgpath.py SET.pkl [NPROC]"""
import sys, pickle, collections
from multiprocessing import Pool
from probe_x1chain import Ctx, SROT


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = []
    if not M < SROT: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    n = len(M)
    for b in range(n - 1):
        if M[b][2] != 0 or M[b][1] == 0 or C.upg(b) != b + 1: continue
        m = C.e.par(1, b); p0 = C.e.par(0, b)
        if m is None or m == p0: continue
        path = [b]
        while path[-1] != m: path.append(C.e.par(0, path[-1]))
        path.reverse()
        steps = ''
        for t in range(len(path) - 1):
            p_, e_ = path[t], path[t + 1]
            steps += 'B' if M[e_] == C.e.bump(p_) else 'C' if C.counted(p_, e_) else 'U'
        e1 = path[1]
        cl = C.CL(m)
        key = 'uncounted step %s; steps %s; row2(e1) %d; col(e1) = col(b+1) %s; e1 last counted of m %s' % (
            'B' in steps or 'U' in steps, steps[:6], M[e1][2], M[e1] == M[b + 1], bool(cl) and cl[-1] == e1)
        cnt[key] += 1
        if not ('B' in steps or 'U' in steps) and len(ex) < 3:
            ex.append((n, ''.join('(%d,%d,%d)' % t for t in M), 'm', m, 'b', b))
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = []
    with Pool(npr) as pool:
        for cc, e in pool.imap_unordered(measure, data, chunksize=200):
            tot.update(cc); exs.extend(e)
    for kk, v in sorted(tot.items()): print(v, kk)
    for e in sorted(exs, key=lambda e: e[0])[:3]: print('EX', e)
