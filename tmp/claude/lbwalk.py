"""Lower bound along the column walk (2026-11-15). A standard below SRO, x last column, N = A[n], n = 2..NMAX.
eta = natT(n - 2) if the path kind of val(A) is 'succ' (t = 0, 2), eta = o_N(x) if 'diag' (t = 1).
Walk (colwalk.walk) from ('o', Rt), Rt = last root of A. For every call (kind, i) on the walk with i < x:
  LB: fsD(val_A(call), eta) <= val_N(call);  UB: val_N(call) < val_A(call);  same: val_N(call) == val_A(call).
Frame ingredients at each step of the walk (are the non-walk parts of the frame the same in N?):
  o-step (o,i) -> (o,e): v same, CL_N(i) has CL_A(i)[:idx(e)+1] as a prefix, earlier counted values same,
                         extra counted children of i in N after e (count)
  o-step (o,i) -> (v,i): CL_N(i) empty
  v-step upg (v,i) -> (v,k): upg_N(i) == k, v(par1 i) same
  v-step bump (v,i) -> (o,k): last bump child and its last child same in N, v(par1 i) same, earlier bump terms same
Also: changed calls (i < x) off the walk: LB / UB there.
usage: CAP=.. nice -n 15 python3 lbwalk.py NMAX set-name...
"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfCofL']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt
import probe as PL          # WfCofL/probe.py: fsD, path, le, ttype, badroot
import trio
from pv2 import load
from colwalk import walk
NMAX = 3
def natT(k):
    t = Z
    for _ in range(k): t = (Z, Z, t)
    return t
def mstr(M): return ''.join('(%d,%d,%d)' % c for c in M)
def val(C, call): return C.o(call[1]) if call[0] == 'o' else C.v(call[1])
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    def note(key, ok, info=None):
        cnt['%s=%s' % (key, ok)] += 1
        if not ok and (key not in ex or len(M) < ex[key][0]): ex[key] = (len(M), mstr(M), info)
    if not M < SRO: return cnt, ex
    x = len(M) - 1
    if x < 1 or M[x] == (0, 0, 0): return cnt, ex
    CA = Ctx(M)
    if not CA.ok: return cnt, ex
    t = PL.ttype(M)
    tA = CA.e.value()
    p = PL.path(tA)
    if p is None: return cnt, ex
    kind = p[0]
    Rt = max(i for i in range(len(M)) if M[i] == (0, 0, 0))
    seen, stop = walk(CA, M, ('o', Rt))
    onwalk = set(seen)
    tag = 't%d' % t
    cnt['%s kind=%s' % (tag, kind)] += 1
    for n in range(2, NMAX + 1):
        N = [tuple(q) for q in trio.expand([list(q) for q in M], n)]
        CN = Ctx(N)
        if not CN.ok: cnt['N not ok'] += 1; continue
        eta = natT(n - 2) if kind == 'succ' else CN.o(x)
        for j, call in enumerate(seen):
            k_, i = call
            if i >= x: continue
            old, new = val(CA, call), val(CN, call)
            if old == new: note('%s walk %s same' % (tag, k_), True); continue
            note('%s walk %s LB' % (tag, k_), PL.le(PL.fsD(old, eta), new), (n, call))
            note('%s walk %s UB' % (tag, k_), lt(new, old), (n, call))
            if j + 1 >= len(seen): continue
            nk, ni = seen[j + 1]
            if k_ == 'o' and nk == 'o':
                note('%s of v same' % tag, CN.v(i) == CA.v(i), (n, call))
                cla, cln = CA.CL(i), CN.CL(i)
                pre = cln[:len(cla)] == cla
                note('%s of CL prefix' % tag, pre, (n, call))
                if pre:
                    note('%s of earlier same' % tag, all(CN.o(d) == CA.o(d) for d in cla[:-1]), (n, call))
                    cnt['%s of extra=%d' % (tag, min(len(cln) - len(cla), 3))] += 1
            elif k_ == 'o' and nk == 'v':
                note('%s ov CL_N empty' % tag, CN.CL(i) == [], (n, call))
            elif k_ == 'v' and nk == 'v':
                note('%s vu upg same' % tag, CN.upg(i) == ni, (n, call))
                note('%s vu vpar same' % tag, CN.vOpt1(i) == CA.vOpt1(i), (n, call))
            else:
                bb = CA.e.bump(i)
                ja = [j_ for j_ in CA.ch(i) if M[j_] == bb]
                jn = [j_ for j_ in CN.ch(i) if N[j_] == CN.e.bump(i)]
                note('%s vb bump kids same' % tag, ja == jn, (n, call))
                note('%s vb vpar same' % tag, CN.vOpt1(i) == CA.vOpt1(i), (n, call))
                if ja == jn:
                    note('%s vb last kids prefix' % tag, CN.ch(ja[-1])[:len(CA.ch(ja[-1]))] == CA.ch(ja[-1]), (n, call))
                    note('%s vb earlier terms same' % tag,
                         all(CN.bumpTerm(i, j_) == CA.bumpTerm(i, j_) for j_ in ja[:-1]), (n, call))
        # changed calls off the walk
        for i in range(x):
            for k_ in ('o', 'v'):
                call = (k_, i)
                if call in onwalk: continue
                old, new = val(CA, call), val(CN, call)
                if old == new: continue
                note('%s OFF %s changed' % (tag, k_), False, (n, call))
                cnt['%s OFF %s LB=%s' % (tag, k_, PL.le(PL.fsD(old, eta), new))] += 1
                cnt['%s OFF %s UB=%s' % (tag, k_, lt(new, old))] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    NMAX = int(sys.argv[1])
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[2:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(4) as pool:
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
