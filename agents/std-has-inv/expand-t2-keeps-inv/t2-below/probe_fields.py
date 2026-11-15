"""t2-below: the fields of T2BelowAtV3U2, one by one and by seed case (2026-11-15).

usage: CAP=6000 nice -n 15 python3 probe_fields.py NPROC SET.pkl ...   (set names as in inv3v3_inputs_sets_20261101.json)

For each standard M < SRO with last column x of type t = 2 (r = P_2(x), q = P_0(x)) and n = 2, 3, N = M[n]:
case: qr (q = r, nothing upgrades to x), sv (q = r, x-1 upgrades to x), qn (q != r, q last counted child of r),
      C1 (q != r, q not the last counted child of r, upg(x-1) = none), C2 (the same with upg(x-1) = some k).
Fields (Lean T2BelowResXU2), all at the seed p = r:
  F1a RClaimU  : sufficient certificate of codex's audit (rclaim_cert); UNRESOLVED is not a counterexample
  F1b REr      : X' != X -> X = P + psi, X' = P + T', T' != 0
  F2a Lhd z (o_N r) (o_M r), F2b isOT (o_N r), F2c cvals_N(r) non-increasing
  F3a isOT (o_N q), F3b cvals_N(q) non-increasing            (q != r)
  F4a AbsWNxU (AbsAt / BadAbsShape / UpgAbsShape), F4b NotBumpKidXU          (bnd = x)
Structure (for the proofs):
  S.clN     : CL_N(r) relative to CL_M(r): same / +q / other;   S.clNq: CL_N(q) == [x]
  S.vr      : v_N(r) == v_M(r)
  S.pre     : the o of the counted children of r in N before the last one equal those of M
  S.lastrel : last child of CL_N(r): o_N == o_M / lhd / lt / other
  S.trig    : trigger of the last frame of r in M and in N
  S.same    : o_N(r) == o_M(r)
"""
import sys, os, json, collections, random
sys.path.insert(0, '/home/koteitan/proofs/trio/tmp/codex')
import inv3v3_inputs_audit_20261101 as B
import inv3v3_upg_inputs_audit_20261103 as U
A = B.A
from probe_inv3_prefix import Z, lt, le, isOT, spa, sumN, summ
from lhd_exact import lhd

def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)

def case_of(C, M, x, r, q):
    if q == r:
        ups = [j for j in range(len(M)) if C.upg(j) == x]
        if not ups: return 'qr'
        return 'sv' if C.upg(x - 1) == x else 'q=r,other-upg'
    cl = C.CL(r)
    if cl and cl[-1] == q: return 'qn'
    return 'C1' if C.upg(x - 1) is None else 'C2'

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
    cnt['case %s' % cs] += 1
    def note(k, ok, info=None):
        key = '%s %s' % (cs, k)
        cnt[key + (' ok' if ok else ' FAIL')] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), str(info)[:300])
    def tally(k, v, info=None):
        key = '%s %s = %s' % (cs, k, v)
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), str(info)[:300])
    for n in (2, 3):
        N = [tuple(c) for c in B.trio.expand([list(c) for c in M], n)]; CN = A.ctx(N)
        if not CN.ok: note('eval N', False, n); continue
        old, new = C.o(r), CN.o(r)
        # --- field group 2
        note('F2a Lhd', lhd(new, old), n)
        note('F2b OT', isOT(new), n)
        note('F2c dec', A.dec([CN.o(c) for c in CN.CL(r)]), n)
        # --- field group 1
        if old and new and old[0] == new[0] and old[2] == new[2] == Z:
            cert = B.rclaim_cert(old[0], new[1], old[1])
            tally('F1a RClaimU cert', cert if cert else 'UNRESOLVED', n)
            note('F1b REr', B.rer(old[1], new[1]), n)
            xs, ys = summ(old[1]), summ(new[1])
            tally('S.arg', 'same' if xs == ys else ('lhd' if lhd(new[1], old[1]) else ('lt' if lt(new[1], old[1]) else 'ge')), n)
        else:
            note('F1 form (same index)', False, n)
        # --- field group 3
        if q != r:
            note('F3a OT q', isOT(CN.o(q)), n)
            note('F3b dec q', A.dec([CN.o(c) for c in CN.CL(q)]), n)
            tally('S.clNq', 'x' if CN.CL(q) == [x] else ('M+x' if CN.CL(q) == C.CL(q) + [x] else 'other'), (n, C.CL(q), CN.CL(q)))
        # --- field group 4
        c4, e4 = U.check_inputs(M, C, CN, x, 'F4')
        for k, v in c4.items(): cnt['%s %s' % (cs, k)] += v
        for k, v in e4.items():
            key = '%s %s' % (cs, k)
            if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), v['info'][:300])
        # --- structure
        clM, clN = C.CL(r), CN.CL(r)
        tally('S.clN', 'same' if clN == clM else ('+q' if clN == clM + [q] else ('+x' if clN == clM + [x] else 'other')), (n, clM, clN))
        tally('S.vr', CN.v(r) == C.v(r), n)
        tally('S.same o(r)', new == old, n)
        pre_same = all(CN.o(d) == C.o(d) for d in clN[:-1] if d < x)
        tally('S.pre same', pre_same, n)
        if clN:
            c = clN[-1]
            if c <= x and c in clM:
                a, b = CN.o(c), C.o(c)
                rel = 'eq' if a == b else ('lhd' if lhd(a, b) else ('lt' if lt(a, b) else 'gt'))
            else:
                rel = 'new child'
            tally('S.lastrel', rel, (n, c))
            V = C.v(r)
            def trig(Cx, cl):
                if not cl: return None
                pre = spa(Cx.v(r), sumN([Cx.o(d) for d in cl[:-1]]))
                s, y, _ = Cx.o(cl[-1])
                return lt(pre, y) and lt((Cx.v(r), Z, Z), (s, y, Z))
            tally('S.trig (M,N)', (trig(C, clM), trig(CN, clN)), n)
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
        tot['matrices read'] += len(data)
        with Pool(nproc, maxtasksperchild=200) as pool:
            for c, e in pool.imap_unordered(work, [data[j:j + 25] for j in range(0, len(data), 25)]):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
        print('# done', f, flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
