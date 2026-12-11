"""bump-weak-src (2026-12-11): a general form behind WeakCSUpg.  In its instances P_0(k) = P_1(i), and what is asked is
to pass the domination of components from v(P_1 i) to v(P_0 i).  DomG: for every column i of a standard matrix with
row 1 nonzero and P_1(i) != P_0(i), with a = v(P_1 i), a' = v(P_0 i), and every level u <= a (the breakpoints of
probe_dropres.levels): every component d of a at the level u (OT.comps) is at most some component of a' at the level u.
Counted by row 2 of i and by whether a <= a'.
usage: nice -n 15 python3 probe_domg.py SET.pkl [NPROC]"""
import sys, pickle, collections
R = '/home/koteitan/proofs/trio'
sys.path.insert(0, R + '/tools')
from multiprocessing import Pool
from probe_inv3_prefix import Ctx, Z, lt, le
from lhd_exact import comps
from probe_dropres import levels
import ytosk_eval as Y


def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)


def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for i in range(len(M)):
        if M[i][1] == 0: continue
        p, q = C.e.par(1, i), C.e.par(0, i)
        if p is None or q is None or p == q: continue
        a, a2 = C.v(p), C.v(q)
        ok = True; bad = None
        for u in levels(a, a2):
            c2 = comps(u, a2)
            for d in comps(u, a):
                if not any(le(d, e) for e in c2):
                    ok = False; bad = (Y.tstr(u), Y.tstr(d)); break
            if not ok: break
        key = 'DomG %s; row 2 of i %s; a <= a2 %s' % (ok, 'zero' if M[i][2] == 0 else 'nonzero', le(a, a2))
        cnt[key] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]):
            ex[key] = (len(M), mstr(M), 'i', i, 'P_1', p, 'P_0', q, 'a', Y.tstr(a), 'a2', Y.tstr(a2), 'u, d', bad)
    return cnt, ex


if __name__ == '__main__':
    f = sys.argv[1]; npr = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    data = pickle.load(open(f, 'rb'))
    print('set', f.split('/')[-1], 'matrices', len(data), flush=True)
    tot = collections.Counter(); exs = {}
    with Pool(npr) as pool:
        for c, e in pool.imap_unordered(measure, data, chunksize=100):
            tot.update(c)
            for k, v in e.items():
                if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k in sorted(exs): print('EX', exs[k])
