"""c1-lit-untop (2026-11-20): the components of the last child.  For every column a with children in a standard matrix M
(below SRO), b = its last child, and each level u <= v(a) in {0} ∪ {every subscript occurring in o(a) or o(b)} (this covers
every level: comps u t changes only when u passes a subscript of t): is every component of
o(b) at u a component of o(a) at u ('inherits'), and of the argument of o(a) at u?  Classified by the kind of b:
bump child, counted child, or an upgrade target that is topped (not counted).
usage: nice -n 15 python3 probe_lastkid.py FAMILY.pkl NPROC"""
import sys, pickle, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, comps
from multiprocessing import Pool
SROT = [tuple(c) for c in SRO]
def ms(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def subs(t, acc):
    while t:
        acc.add(t[0]); subs(t[0], acc); subs(t[1], acc); t = t[2]
def measure(M):
    M = [tuple(c) for c in M]; cnt = collections.Counter(); ex = {}
    if not M < SROT or len(M) < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for a in range(len(M)):
        ch = C.ch(a)
        if not ch: continue
        b = ch[-1]
        kind = 'bump' if M[b] == C.e.bump(a) else ('counted' if C.counted(a, b) else 'upg-topped')
        ok = True; okA = True; ya = C.o(a)[1]
        U = {Z}; subs(C.o(a), U); subs(C.o(b), U)
        for u in U:
            if lt(C.v(a), u): continue
            ca = comps(u, C.o(a)); cy = comps(u, ya)
            for g in comps(u, C.o(b)):
                if g not in ca: ok = False
                if g not in cy: okA = False
        k = 'last child %s: %s, into the argument of o(a): %s' % (kind, 'inherits' if ok else 'FAILS', okA)
        cnt[k] += 1
        if k not in ex or len(M) < ex[k][0]: ex[k] = (len(M), ms(M), a, b)
    return cnt, ex
def work(batch):
    tot = collections.Counter(); exs = {}
    for M in batch:
        c, e = measure(M); tot.update(c)
        for kk, v in e.items():
            if kk not in exs or v[0] < exs[kk][0]: exs[kk] = v
    return tot, exs
if __name__ == '__main__':
    data = pickle.load(open(sys.argv[1], 'rb'))
    tot = collections.Counter(); best = {}
    with Pool(int(sys.argv[2])) as pool:
        for c, e in pool.imap_unordered(work, [data[i:i + 200] for i in range(0, len(data), 200)]):
            tot.update(c)
            for kk, v in e.items():
                if kk not in best or v[0] < best[kk][0]: best[kk] = v
    for kk, v in sorted(tot.items()): print(v, kk)
    for kk, v in sorted(best.items()): print('EX', kk, v)
    print('exit=0')
