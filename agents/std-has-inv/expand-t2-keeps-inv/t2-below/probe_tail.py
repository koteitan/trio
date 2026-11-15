"""t2-below, the seed part: the candidate residual SeedTail (2026-11-15).
usage: CAP=6000 nice -n 15 python3 probe_tail.py NPROC SET.pkl ...
For N = M[n] (n = 2, 3), V = v_M(r), o_M(r) = psi_V(X), o_N(r) = psi_V(X'):
  shape : X = P + t, X' = P + t' with single summands t = psi_a(x), t' = psi_a'(x'), t' < t, V < a'
  dom   : for every level u <= V and every g in comps u t':  g <= X'  or  g <= d for some d in comps u P ++ comps u V
          (levels: 0, V and every subscript occurring in t', P, V; comps changes only there)
  domV  : the same at the level u = V only, with g < X' or g <= d in comps V P   (what the standard form of o_N(r) needs)
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
A = B.A
from probe_inv3_prefix import Z, lt, le, summ
from lhd_exact import comps, indices
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_fields import case_of, mstr

def mk(ts):
    t = Z
    for x in reversed(ts): t = (x[0], x[1], t)
    return t

def one(raw):
    M = [tuple(c) for c in raw]; cnt = collections.Counter(); ex = {}
    if len(M) < 2 or not M < B.SRO: return cnt, ex
    x = len(M) - 1
    if M[x][2] != 1: return cnt, ex
    C = A.ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x); q = C.e.par(0, x)
    if r is None or q is None: return cnt, ex
    cs = case_of(C, M, x, r, q)
    def note(k, ok, info=None):
        key = '%s %s' % (cs, k)
        cnt[key + (' ok' if ok else ' FAIL')] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), str(info)[:300])
    V = C.v(r)
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: continue
        old, new = C.o(r), CN.o(r)
        if not (old and new and old[0] == new[0] == V and old[2] == new[2] == Z): note('form', False, n); continue
        xs, ys = summ(old[1]), summ(new[1])
        ok = bool(xs) and len(ys) == len(xs) and ys[:-1] == xs[:-1]
        if ok:
            t, tp = xs[-1], ys[-1]
            ok = lt((tp[0], tp[1], Z), (t[0], t[1], Z)) and lt(V, tp[0])
        note('shape', ok, n)
        if not ok: continue
        P = mk(xs[:-1]); tp1 = (tp[0], tp[1], Z); Xp = new[1]
        us = {Z, V}; indices(tp1, us); indices(P, us); indices(V, us)
        bad = None
        for u in us:
            if lt(V, u): continue
            dom = comps(u, P) + comps(u, V)
            for g in comps(u, tp1):
                if le(g, Xp) or any(le(g, d) for d in dom): continue
                bad = (n, u, g); break
            if bad: break
        note('dom', bad is None, bad)
        badV = None
        for g in comps(V, tp1):
            if lt(g, Xp) or any(le(g, d) for d in comps(V, P)): continue
            badV = (n, g); break
        note('domV', badV is None, badV)
    return cnt, ex

def work(batch):
    cnt = collections.Counter(); ex = {}
    for M in batch:
        try: c, e = one(M)
        except Exception as err:
            c = collections.Counter({'EXCEPTION': 1}); e = {'EXCEPTION': (len(M), mstr(M), repr(err)[:300])}
        cnt.update(c)
        for k, v in e.items():
            if k not in ex or v[0] < ex[k][0]: ex[k] = v
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    nproc = int(sys.argv[1]); assert 1 <= nproc <= 2
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    for f in sets:
        data = A.load(f)
        if CAP and len(data) > CAP:
            random.seed(11); data = random.sample(list(data), CAP)
        with Pool(nproc, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [data[j:j + 25] for j in range(0, len(data), 25)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print('# done', f, flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
