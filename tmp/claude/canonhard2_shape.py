"""HCanonHard2 (V3CanonBump.lean) cases: adjacent children a < b of p, e1 = e1 p + 1, e2 = 1, P1 = p (both),
upg(a-1) = a, a topped, children a != [], upg(b-1) != b, b counted, b has a bump child.  Goal v(b) <= v(a).
Shape: number of bump children of a (m) and of b (k), all children of a bump?, first differing bump term, G values."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
import ytosk_eval as Y
from pv2 import load
def one(M, cnt, ex):
    C = Ctx(M)
    if not C.ok: return
    for p in range(len(M)):
        ch = C.ch(p)
        for a, b in zip(ch, ch[1:]):
            if not (M[a][1] == M[p][1] + 1 and M[a][2] == 1 and C.e.par(1, a) == p): continue
            if not (M[b][1] == M[p][1] + 1 and M[b][2] == 1 and C.e.par(1, b) == p): continue
            if not (a >= 1 and C.upg(a - 1) == a and C.e.topped(a) and C.ch(a)): continue
            if C.upg(b - 1) == b or not C.counted(p, b): continue
            bb = C.e.bump(b)
            if not any(M[j] == bb for j in C.ch(b)): continue
            cnt['cases'] += 1
            ta = [C.bumpTerm(a, j) for j in C.ch(a)]; tb = [C.bumpTerm(b, j) for j in C.ch(b)]
            na = [t for t in ta if t != Z]; nb = [t for t in tb if t != Z]
            cnt['allbump_a=%s' % (len(na) == len(ta))] += 1
            cnt['m=%d k=%d' % (min(len(na), 3), min(len(nb), 3))] += 1
            Ea = sumN([ONE] + ta); Eb = sumN([ONE] + tb)
            bleaf = all(not C.ch(j) for j in C.ch(b) if M[j] == bb)
            aleaf = all(not C.ch(j) for j in C.ch(a))
            cnt['bleaf=%s aleaf=%s' % (bleaf, aleaf)] += 1
            if not bleaf:
                cnt['nonleaf: Eb<Ea' if lt(Eb, Ea) else ('nonleaf: Eb=Ea' if Eb == Ea else 'nonleaf: Eb>Ea!')] += 1
            cnt['Eb<Ea' if lt(Eb, Ea) else ('Eb=Ea' if Eb == Ea else 'Eb>Ea!')] += 1
            i = next((i for i in range(min(len(na), len(nb))) if na[i] != nb[i]), None)
            if i is None: cnt['prefix: k<=m %s' % (len(nb) <= len(na))] += 1
            else: cnt['firstdiff@%d %s' % (min(i, 2), 'b<a' if lt(nb[i], na[i]) else 'b>a')] += 1
            key = 'm%d_k%d' % (min(len(na), 3), min(len(nb), 3))
            if key not in ex or len(M) < len(ex[key][0]):
                ex[key] = (''.join('(%d,%d,%d)' % t for t in M), p, a, b, [Y.tstr(t) for t in na], [Y.tstr(t) for t in nb])
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if M < SRO: one(M, cnt, ex)
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in sorted(exs.items()): print('EX', k, v)
