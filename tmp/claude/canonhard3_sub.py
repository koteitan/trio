"""HCanonHard3 cases (HCanonHard2 with some bump child of b having children): compare the first bump children
j_a (of a) and j_b (of b): subtrees as column lists, G = sum of o over children, upg targets leaving the subtree."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
import ytosk_eval as Y
from pv2 import load
def subt(M, i):
    out = [i]
    for k in range(i + 1, len(M)):
        if M[k][0] > M[i][0]: out.append(k)
        else: break
    return out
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
            jb = [j for j in C.ch(b) if M[j] == bb]
            if not jb or all(not C.ch(j) for j in jb): continue
            cnt['cases'] += 1
            ja = C.ch(a)
            Ga = [sumN([C.o(k) for k in C.ch(j)]) for j in ja]
            Gb = [sumN([C.o(k) for k in C.ch(j)]) for j in jb]
            Sa = [M[k] for k in subt(M, ja[0])]; Sb = [M[k] for k in subt(M, jb[0])]
            if Sa == Sb:
                cnt['sub1 equal; G1 %s' % ('eq' if Ga[0] == Gb[0] else ('b<a' if lt(Gb[0], Ga[0]) else 'b>a'))] += 1
            else:
                cnt['sub1 %s; G1 %s' % ('a>b' if Sa > Sb else 'a<b', 'eq' if Ga[0] == Gb[0] else ('b<a' if lt(Gb[0], Ga[0]) else 'b>a'))] += 1
            # upg targets of columns in subT(j_b) / subT(j_a) that leave the subtree
            for tag, j in (('a', ja[0]), ('b', jb[0])):
                st = set(subt(M, j))
                for k in st:
                    u = C.upg(k)
                    if u is None or u in st: continue
                    kind = 'next' if u == max(st) + 1 else ('a' if u == a else ('b' if u == b else ('p' if u == p else 'other')))
                    cnt['upg_out_%s=%s' % (tag, kind)] += 1
            key = 'eq' if Sa == Sb else 'ne'
            if key not in ex or len(M) < len(ex[key][0]):
                ex[key] = (''.join('(%d,%d,%d)' % t for t in M), p, a, b, ja[0], jb[0])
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
