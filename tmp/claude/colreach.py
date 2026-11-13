"""ColReach(i) for every column i (2026-11-14): z = last column of subT(i). The column walk from ('o', i)
(colwalk.walk, stopping when it leaves subT(i) or stops) visits ('v', z), or stops at ('v', P_0 z) when z is a bump child.
Also: for consecutive children e < e' of a column with e' uncounted and not bump: upg(last of subT(e)) == e'?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z
from pv2 import load
from colwalk import walk
def lastof(M, i):
    z = i
    for k in range(i + 1, len(M)):
        if M[k][0] > M[i][0]: z = k
        else: break
    return z
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter(); ex = {}
    if not M < SRO: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    for i in range(len(M)):
        z = lastof(M, i)
        seen, stop = walk(C, M, ('o', i))
        inside = []
        for call in seen:
            if not (i <= call[1] <= z): break
            inside.append(call)
        pz = C.e.par(0, z)
        zb = pz is not None and M[z] == C.e.bump(pz)
        ok = ('v', z) in inside or (zb and inside and inside[-1] == ('v', pz))
        cnt['ColReach=%s' % ok] += 1
        if not ok and 'cr' not in ex or (not ok and len(M) < len(ex['cr'][0])):
            ex['cr'] = (''.join('(%d,%d,%d)' % c for c in M), i, z, inside[-5:], stop)
        ch = C.ch(i)
        for e, e2 in zip(ch, ch[1:]):
            if M[e2] == C.e.bump(i) or C.counted(i, e2): continue
            cnt['upg(z_e)=e2: %s' % (C.upg(lastof(M, e)) == e2)] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter(); exs = {}
    with Pool(3) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v[0]) < len(exs[k][0]): exs[k] = v
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in exs.items(): print('EX', k, v)
