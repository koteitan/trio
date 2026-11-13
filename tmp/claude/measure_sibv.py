"""SibV candidate (2026-11-13): siblings a < b of p (row-0 children) with col a = col b.
Compare v(b) vs v(a) and o(b) vs o(a). Classify by the status of a and b:
 r2 = row 2 of the column, T = topped, U = some column upgrades to it (in upgs), C = counted in o(p).
Pairs: 'cons' = consecutive children, 'all' = any a < b.
Usage: nice -n 15 python3 measure_sibv.py [set names...]   (default: all 86 sets)"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
from pv2 import load

def cmp(x, y):
    if x == y: return 'eq'
    if lt(x, y): return 'lt'
    if lt(y, x): return 'gt'
    return 'inc'

def st(C, p, a):
    return '%d%s%s%s' % (C.M[a][2], 'T' if C.e.topped(a) else 't', 'U' if a in C.e.upgs else 'u',
                         'C' if C.counted(p, a) else 'c')

def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    cnt['mats'] += 1
    for p in range(len(M)):
        ch = C.ch(p)
        for i, a in enumerate(ch):
            for j in range(i + 1, len(ch)):
                b = ch[j]
                if M[a] != M[b]: continue
                kind = 'cons' if j == i + 1 else 'all'
                vc = cmp(C.v(b), C.v(a)); oc = cmp(C.o(b), C.o(a))
                key = '%s.%s>%s' % (kind, st(C, p, a), st(C, p, b))
                cnt['%s.v%s' % (key, vc)] += 1
                cnt['%s.o%s' % (key, oc)] += 1
                cnt['%s.v%s' % (kind, vc)] += 1
                cnt['%s.o%s' % (kind, oc)] += 1
                for tag, c in (('v', vc), ('o', oc)):
                    if c in ('gt', 'inc'):
                        k = '%s.%s.%s' % (kind, tag, c)
                        if k not in ex or len(M) < len(ex[k][0]): ex[k] = (M, p, a, b)
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    if len(sys.argv) > 1:
        sets = [f for f in sets if any(f.endswith('/' + a) or f.endswith('/' + a + '.pkl') for a in sys.argv[1:])]
    import os
    sets.sort(key=os.path.getsize)
    tot = collections.Counter(); exs = {}
    with Pool(4) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
            summ = {k: v for k, v in tot.items() if k.count('.') == 1 or k == 'mats'}
            print(f.split('/')[-1], json.dumps(summ), flush=True)
            bad = {k: v for k, v in tot.items() if k.endswith('vgt') or k.endswith('ogt') or k.endswith('inc')}
            if bad: print('  BAD', json.dumps(bad), {k: v for k, v in exs.items()}, flush=True)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    print('EX', exs)
