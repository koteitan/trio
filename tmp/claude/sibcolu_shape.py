"""SibColU (V3SibCol.lean) cases: adjacent children u < w of p, col u = col w, col u != bump p, not both counted.
Classify: e2 = 0 / e2 = 1 with w having no bump child / all bump children of w leaves / some non-leaf bump child of w.
Also the status of u and w (topped, upgraded-to, counted) and whether v(w) <= v(u)."""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, sumN
from pv2 import load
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
            cnt['cases'] += 1
            ok = le(C.v(w), C.v(u))
            if M[u][2] == 0:
                kind = 'e2=0'
            else:
                bb = C.e.bump(w)
                jw = [j for j in C.ch(w) if M[j] == bb]
                if not jw: kind = 'e2=1 w:no bump child'
                elif all(not C.ch(j) for j in jw): kind = 'e2=1 w:bump leaves'
                else: kind = 'e2=1 w:nonleaf bump'
            cnt[kind] += 1
            cnt['%s u%s w%s' % (kind, 'C' if cu else 'c', 'C' if cw else 'c')] += 1
            if not ok:
                cnt['FAIL ' + kind] += 1
                if kind not in ex or len(M) < len(ex[kind]): ex[kind] = M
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
                    if k not in exs or len(v) < len(exs[k]): exs[k] = v
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
