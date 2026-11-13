"""SibColU3 cases (SibColU with a bump child of w having children): structure of u, w and first bump children."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
from pv2 import load
def subt(M, i):
    out = [i]
    for k in range(i + 1, len(M)):
        if M[k][0] > M[i][0]: out.append(k)
        else: break
    return out
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for p in range(len(M)):
        ch = C.ch(p)
        for u, w in zip(ch, ch[1:]):
            if M[u] != M[w] or M[u] == C.e.bump(p): continue
            cu, cw = C.counted(p, u), C.counted(p, w)
            if cu and cw: continue
            bb = C.e.bump(w)
            jw = [j for j in C.ch(w) if M[j] == bb]
            if not jw or all(not C.ch(j) for j in jw): continue
            cnt['cases'] += 1
            ju = [j for j in C.ch(u) if M[j] == bb]
            Su = [M[k] for k in subt(M, u)]; Sw = [M[k] for k in subt(M, w)]
            cnt['Sw prefix of Su=%s' % (Su[:len(Sw)] == Sw)] += 1
            cnt['Sw==Su=%s' % (Su == Sw)] += 1
            cnt['status u%s%s%s w%s%s%s' % ('T' if C.e.topped(u) else 't', 'U' if u in C.e.upgs else 'u', 'C' if cu else 'c',
                                           'T' if C.e.topped(w) else 't', 'U' if w in C.e.upgs else 'u', 'C' if cw else 'c')] += 1
            cnt['upg(w-1)=w %s' % (C.upg(w - 1) == w)] += 1
            cnt['nbump u=%d w=%d' % (min(len(ju), 3), min(len(jw), 3))] += 1
            Eu = sumN([ONE] + [C.bumpTerm(u, j) for j in C.ch(u)]); Ew = sumN([ONE] + [C.bumpTerm(w, j) for j in C.ch(w)])
            cnt['Ew<Eu' if lt(Ew, Eu) else ('Ew=Eu' if Ew == Eu else 'Ew>Eu!')] += 1
            if ju:
                S1u = [M[k] for k in subt(M, ju[0])]; S1w = [M[k] for k in subt(M, jw[0])]
                cnt['first bump subtree %s' % ('eq' if S1u == S1w else ('u>w' if S1u > S1w else 'u<w'))] += 1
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
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
