"""c1-star probe (2026-11-15): the residuals C1RuleC, C1RuleB, C1Form (Ytosk/lean/Ytosk/V3ALbBFlow.lean).
A in class bump, sub-class C1 (q != r, q not the last counted child of r, upg(x-1) = none).
rho = valuation of A, tau = valuation of T = A.take x, V = v(r), s' = V + w^(1 + bump terms of q before x) (qnS),
sh = sh_{V,s'}, shf(t) = s' + sh(t - V).
  SVk d : fsD(v_A(d), k) <= shf^k(v_T(d))
  SAk d : d = r: fsD(arg o_A(r), k) <= sh^k(arg o_T(r));  d != r: fsD(o_A(d), k) <= sh^k(o_T(d))
ChgX: the closure of the Lean definition (V3Chg.lean): leaf, supg, scnt, snb, ochild, ov, vpar, vupg, vbump.
HighD r d: r is a strict row-0 ancestor of d and every column on the path below r has row 1 above that of r.
FPV d : ChgX(v,d) and SVk d and CL_T(d) = [];   FPA d : ChgX(o,d) and SAk d.
RuleC: w < x, j child of w, j < x, j counted in T, no later child < x counted in T, HighD r j, FPV j or FPA j  =>  SAk w
RuleB: w < x, HighD r w, w != q, j the last bump child of w among the children < x, j != q, k' the last child of j,
       HighD r k', FPV k' or FPA k'  =>  SVk w
usage: CAP=6000 KMAX=3 ALL=1 nice -n 15 python3 p8_rules.py      (or set names; big sets under the lock)"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN
import probe as PL
import ytosk_eval as Y
from pv2 import load
KMAX = int(os.environ.get('KMAX', '3'))
le = PL.le
ONE = (Z, Z, Z)
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def last(t):
    while t and t[2]: t = t[2]
    return t
def sh(V, V2, t):
    if not t: return Z
    s, y, c = t
    if lt(V, s): return (Y.add(V2, sh(V, V2, Y.sub(s, V))), sh(V, V2, y), sh(V, V2, c))
    return (s, y, sh(V, V2, c))
def shf(V, V2, s): return Y.add(V2, sh(V, V2, Y.sub(s, V)))
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None or M[x] != CA.e.bump(q): return cnt, ex
    r = CA.e.par(2, x)
    cl = CA.CL(r)
    if cl and cl[-1] == q: return cnt, ex
    if CA.upg(x - 1) is not None: return cnt, ex
    T1 = Ctx(M[:-1])
    if not T1.ok: return cnt, ex
    cnt['C1'] += 1
    par0 = lambda i: CA.e.par(0, i)
    V = CA.v(r)
    s1 = Y.add(V, Y.omega(sumN([ONE] + [CA.bumpTerm(q, d) for d in CA.ch(q) if d < x])))
    XM = CA.o(r)[1]
    note('C1Form: X_M != 0, not succ', XM != Z and last(XM) != ONE)
    # ChgX (structural closure)
    chg = {('o', x)}
    for i in range(x + 1):
        for c in CA.ch(i):
            if c < x and (T1.counted(i, c) != CA.counted(i, c)): chg.add(('o', i))
        if M[i][1] != 0 and M[i][2] != 0 and x in CA.ch(i) and M[x] == CA.e.bump(i): chg.add(('v', i))
    grow = True
    while grow:
        grow = False
        for i in range(x + 1):
            if ('o', i) not in chg:
                if ('v', i) in chg or any(CA.counted(i, c) and ('o', c) in chg for c in CA.ch(i)):
                    chg.add(('o', i)); grow = True
            if ('v', i) not in chg and M[i][1] != 0:
                ok = False
                p1 = CA.e.par(1, i)
                if p1 is not None and ('v', p1) in chg: ok = True
                if M[i][2] == 0:
                    u = CA.upg(i)
                    if u is not None and ('v', u) in chg: ok = True
                else:
                    for j in CA.ch(i):
                        if M[j] == CA.e.bump(i) and any(('o', k2) in chg for k2 in CA.ch(j)): ok = True
                if ok: chg.add(('v', i)); grow = True
    def highD(d):
        if d == r: return False
        c = d
        while c is not None and c != r:
            if not M[r][1] < M[c][1]: return False
            c = par0(c)
        return c == r
    def it(f, t, k):
        for _ in range(k): t = f(t)
        return t
    fo = lambda t: sh(V, s1, t); fv = lambda t: shf(V, s1, t)
    for k in range(KMAX + 1):
        eta = natT(k)
        def SV(d): return le(PL.fsD(CA.v(d), eta), it(fv, T1.v(d), k))
        def SA(d):
            if d == r: return le(PL.fsD(XM, eta), it(fo, T1.o(r)[1], k))
            return le(PL.fsD(CA.o(d), eta), it(fo, T1.o(d), k))
        def FPV(d): return ('v', d) in chg and SV(d) and T1.CL(d) == []
        def FPA(d): return ('o', d) in chg and SA(d)
        note('source SVk q', SV(q), (k,))
        for w in range(x):
            kids = [j for j in CA.ch(w) if j < x]
            # RuleC
            for j in kids:
                if not T1.counted(w, j): continue
                if any(T1.counted(w, j2) for j2 in kids if j2 > j): continue
                if not highD(j): continue
                if not (FPV(j) or FPA(j)): continue
                note('RuleC (w = r: %s)' % (w == r), SA(w), (k, w, j))
            # RuleB
            if highD(w) and w != q:
                for j in kids:
                    if M[j] != CA.e.bump(w): continue
                    if any(M[j2] == CA.e.bump(w) for j2 in kids if j2 > j): continue
                    if j == q: continue
                    kk = CA.ch(j)
                    if not kk: continue
                    k2 = kk[-1]
                    if k2 >= x or not highD(k2): continue
                    if not (FPV(k2) or FPA(k2)): continue
                    note('RuleB', SV(w), (k, w, j, k2))
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0')); NP = int(os.environ.get('NP', '2'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if os.environ.get('ALL', '0') != '1': sets = [f for f in sets if f.split('/')[-1] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100 * 1024 * 1024]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('# done', f.split('/')[-1], len(data), flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
