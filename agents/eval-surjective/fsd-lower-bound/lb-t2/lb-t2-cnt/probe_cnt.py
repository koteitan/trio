"""lb-t2-cnt probe (2026-11-15). Class cnt of tmp/claude/t2base.py: x is not the bump child of q = P_0(x) and
x - 1 does not upgrade to x.  Checks, for A below SRO with last column x of row 2 = 1, N = A[n], n = 2..NMAX:
  cls        : the class (bump first, then upg, otherwise cnt), as t2base.py
  q=r        : in class cnt, q = P_0(x) equals r = P_2(x)
  noupg      : in class cnt, no column upgrades to x (not only x - 1)
  cl-last    : CL_A(r) ends with x
  vx         : v_A(x) = v_A(r) + w
  old-form   : o_A(r) = psi_V(B + Omega_{v(x)}),  B = the state of r before x,  V = v_A(r)
  B-high     : every summand of B is >= Omega_{v(x)}
  vN         : v_N(r) = V
  J          : arg of o_N(r) >= B + Omega_{V + n - 1}        (the claim of the term lemma seqS_lb)
  B-prefix   : arg of o_N(r) = B + (one summand)             (the closed form seqZ_form; needs QRRel.w1)
  LB, LBs    : fsD(o_A(c), n - 2) <= o_N(c), and strictly, at c = r
  UB         : o_N(r) < o_A(r)
  rootLB     : fsD(o_A(Rt), n - 2) <= o_N(Rt) at the last root Rt
"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, app, summ, succ
import probe as PL
import trio
from pv2 import load
ONE = (Z, Z, Z)
W = (Z, ONE, Z)
NMAX = int(os.environ.get('NMAX', '4'))
def le(a, b): return a == b or lt(a, b)
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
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
    if q is None: return cnt, ex
    r = CA.e.par(2, x)
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    cnt['class x: %s' % cls] += 1
    note('%s q=r' % cls, q == r)
    if cls != 'cnt': return cnt, ex
    note('noupg', all(CA.upg(i) != x for i in range(x)))
    if q != r: return cnt, ex
    cl = CA.CL(r)
    note('cl-last', bool(cl) and cl[-1] == x)
    if not cl or cl[-1] != x: return cnt, ex
    V = CA.v(r); s = CA.v(x)
    note('vx', s == app(V, W))
    B = CA.pre(r, cl[:-1])
    note('old-form', CA.o(r) == (V, app(B, (s, Z, Z)), Z))
    note('B-high', all(le((s, Z, Z), g) for g in summ(B)))
    Rt = max(i for i in range(len(M)) if M[i] == (0, 0, 0))
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok:
            cnt['N not ok'] += 1; continue
        eta = natT(n - 2)
        oN = CN.o(r)
        note('vN', oN[0] == V and CN.v(r) == V, n)
        Vn = app(V, natT(n - 1))
        note('J', le(app(B, (Vn, Z, Z)), oN[1]), n)
        sm = summ(oN[1]); sb = summ(B)
        note('B-prefix', len(sm) == len(sb) + 1 and sm[:len(sb)] == sb, n)
        f = PL.fsD(CA.o(r), eta)
        note('LB', le(f, oN), n); note('LBs', lt(f, oN), n)
        note('UB', lt(oN, CA.o(r)), n)
        note('rootLB', le(PL.fsD(CA.o(Rt), eta), CN.o(Rt)), n)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
