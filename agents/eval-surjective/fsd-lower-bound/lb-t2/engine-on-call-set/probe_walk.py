"""The chain from the last root, t = 2 (2026-11-15). Usage: CAP=.. NP=.. python3 probe_walk.py NMAX set-name...

A below SRO, x = last column with row 2 = 1, N = A[n] (n = 2 .. NMAX), eta = natT(n - 2), X = x.
rho = valuation of A, sigma = valuation of N.  D = the calls (b, i), i < x, whose value differs (hOffO / hOffV).
Walk down from (o, Rt), Rt = the last root: at a call u of D,
   (eq)    sigma satisfies the equation of A at u,
   (shape) OShapeS / VShapeS w.r.t. D: exactly one dependency in D, of the four frame types;
if both hold, u is a chain call and the walk goes to that dependency; otherwise the walk stops: u = sb, the
"structural base". E = the calls of the walk.
rb = the "relation base": the lowest call of the walk such that RO / RS holds at it and at every call above it.
With E' = the walk down to rb and the single base rb, every hypothesis of lb_engine_set holds by construction,
except hLeaf (measured) and hSo / hSv (measured).
Measured: where sb and rb are (relative to q = P_0(x)), how many calls are between them, which fields of RO / RS
fail below rb, hLeaf at the frame above rb, the relation at (o, Rt).
"""
import sys, json, collections, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_set import *
from depbranch import deps
NMAX = 3
def relpos(CA, x, q, i):
    if i == q: return 'q'
    if i == x - 1: return 'x-1'
    p = q; h = 0
    while p is not None:
        if p == i: return 'P0^%d q' % h
        p = CA.e.par(0, p); h += 1
    p = x - 1; h = 0
    while p is not None:
        if p == i: return 'P0^%d(x-1)' % h
        p = CA.e.par(0, p); h += 1
    return 'other'
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    def seen(key, info=None):
        cnt[key] += 1
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x][2] != 1: return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    q = CA.e.par(0, x)
    if q is None: return cnt, ex
    xb = M[x] == CA.e.bump(q)
    xu = CA.upg(x - 1) == x
    cls = 'bump' if xb else ('upg' if xu else 'cnt')
    Rt = x
    while M[Rt] != (0, 0, 0): Rt = CA.e.par(0, Rt)
    calls = [(k, i) for i in range(x) for k in ('o', 'v')]
    dp = {u: [w for w in deps(CA, M, u) if w[1] < x] for u in calls}
    for n in range(2, NMAX + 1):
        N = [tuple(c) for c in trio.expand([list(c) for c in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        tag = '%s n=%d' % (cls, n) if n >= 4 else cls
        cnt['%s instances (A, n)' % tag] += 1
        eta = natT(n - 2)
        ro, rv, so, sv = CA.o, CA.v, CN.o, CN.v
        D = set()
        for i in range(x):
            if ro(i) != so(i): D.add(('o', i))
            if rv(i) != sv(i): D.add(('v', i))
        chain = []; u = ('o', Rt)
        while True:
            if u not in D:
                note('%s walk stays in D' % tag, False, (n, u)); break
            k, i = u
            if k == 'o':
                eq = oRhsM(CA, so, sv, i) == so(i); sh = oshape(CA, D, i); bad = ro_fields(eta, ro(i), so(i))
            else:
                eq = vRhsM(CA, M, so, sv, i) == sv(i); sh = vshape(CA, M, D, i); bad = rs_fields(eta, rv(i), sv(i))
            chain.append((u, eq, sh, bad))
            if not (eq and sh is not None): break
            cnt['%s chain frame %s' % (tag, sh[0])] += 1
            u = ('v', i) if sh[0] == 'osub' else (('v', sh[1]) if sh[0].startswith('vupg') else ('o', sh[1]))
        if not chain or chain[-1][0] not in D: continue
        note('%s (o,Rt) relation' % tag, not chain[0][3], (n, chain[0][3]))
        sbu, sbeq, sbsh, sbbad = chain[-1]
        seen('%s sb = (%s, %s) eq=%s shape=%s' % (tag, sbu[0], relpos(CA, x, q, sbu[1]), sbeq, sbsh is not None), (n, sbu))
        j = 0
        while j < len(chain) and not chain[j][3]: j += 1
        # chain[0 .. j-1] satisfy the relation; rb = chain[j-1]
        if j == 0: continue
        rbu = chain[j - 1][0]
        gap = len(chain) - j
        seen('%s rb is %d calls above sb' % (tag, gap), (n, rbu, sbu))
        seen('%s rb = (%s, %s)' % (tag, rbu[0], relpos(CA, x, q, rbu[1])), (n, rbu))
        if gap:
            seen('%s below rb fails: %s at (%s, %s)' % (tag, chain[j][3], chain[j][0][0], relpos(CA, x, q, chain[j][0][1])),
                 (n, chain[j][0]))
            # is the relation false at every call between rb and sb?
            note('%s every call below rb fails' % tag, all(c[3] for c in chain[j:]), (n,))
        # E2 = the closure of rb under dependents (calls below x): every call of E2 other than rb must be a
        # non-base call (in D, equation, shape w.r.t. D with the dependency in E2) and carry the relation
        E2 = {rbu}; grow = True
        while grow:
            grow = False
            for u2 in calls:
                if u2 not in E2 and any(w in E2 for w in dp[u2]): E2.add(u2); grow = True
        for (k, i) in E2:
            if (k, i) == rbu: continue
            if (k, i) not in D:
                note('%s closure(rb) inside D' % tag, False, (n, (k, i), rbu)); continue
            if k == 'o':
                eq = oRhsM(CA, so, sv, i) == so(i); sh = oshape(CA, D, i); bad = ro_fields(eta, ro(i), so(i))
            else:
                eq = vRhsM(CA, M, so, sv, i) == sv(i); sh = vshape(CA, M, D, i); bad = rs_fields(eta, rv(i), sv(i))
            dep_in = sh is not None and (('v', i) if sh[0] == 'osub' else (('v', sh[1]) if sh[0].startswith('vupg') else ('o', sh[1]))) in E2
            note('%s closure(rb) call: equation' % tag, eq, (n, (k, i), rbu))
            note('%s closure(rb) call: shape' % tag, dep_in, (n, (k, i), rbu))
            note('%s closure(rb) call: relation' % tag, not bad, (n, (k, i), rbu, bad))
        cnt['%s closure(rb) = walk=%s' % (tag, E2 == set(c[0] for c in chain[:j]))] += 1
        junk = D - E2
        cnt['%s junk calls (in D, not in closure(rb)): %s' % (tag, 'none' if not junk else 'some')] += 1
        # the scope form: X = col(rb) + 1, D = E = the changed calls with a column <= col(rb), single base rb
        DX_ = {u2 for u2 in D if u2[1] <= rbu[1]}
        note('%s scope form: changed calls up to col(rb) = closure(rb)' % tag, DX_ == {u2 for u2 in E2 if u2[1] <= rbu[1]},
             (n, rbu, sorted(DX_ - E2)))
        # is the subclass "sb above q" the one where q is an upgrade target topped by x?
        if cls == 'bump' and sbu[1] != q:
            note('bump sb above q: q is an upgrade target and x is its last child',
                 (q in CA.e.upgs) and CA.ch(q)[-1] == x and not CA.counted(CA.e.par(0, q), q), (n, sbu))
        for (k, i), _, _, _ in chain[:j]:
            if k == 'o': note('%s hSo' % tag, single(so(i)), (n, i))
            else: note('%s hSv' % tag, isOT(sv(i)), (n, i))
        # hLeaf at the frame above rb
        if j >= 2 and rbu[0] == 'o':
            (k, i), _, sh, _ = chain[j - 2]
            if k == 'o' and sh[0] == 'ochild':
                c = rbu[1]; L = [d for d in CA.ch(i) if d < c]
                a1 = le(so(i), ro(i))
                pre = CA.pre(i, L); s2, y2, _ = so(c)
                trig = lt(pre, y2) and lt((rv(i), Z, Z), (s2, y2, Z))
                a3 = (ro(c)[1] != Z) or (so(c)[1] == Z)
                note('%s hLeaf (some alternative)' % tag, a1 or (not trig) or a3, (n, i, c))
                cnt['%s hLeaf alternatives ub=%s notrig=%s zero=%s' % (tag, a1, not trig, a3)] += 1
            else:
                cnt['%s frame above the o base rb: %s' % (tag, sh[0])] += 1
        elif j >= 2:
            cnt['%s frame above the v base rb: %s' % (tag, chain[j - 2][2][0])] += 1
        else:
            cnt['%s rb = (o, Rt)' % tag] += 1
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    NMAX = int(sys.argv[1])
    CAP = int(os.environ.get('CAP', '0'))
    NP = int(os.environ.get('NP', '2'))
    sets = json.load(open(R + '/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(NP) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            st = collections.Counter()
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c); st.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print('# done', f.split('/')[-1], len(data), flush=True)
            for k, v in sorted(st.items()):
                if '=False' in k or 'scope form' in k or ' rb = ' in k or ' sb = ' in k or 'instances' in k or 'below rb fails' in k:
                    print('   ', v, k, flush=True)
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
