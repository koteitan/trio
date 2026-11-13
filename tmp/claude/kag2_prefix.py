"""In t = 2 frames (r = P_2(x)), n = 2, 3: is V = v_P(r) (P = M[n-1]) a summand-prefix of V' = v_N(r + L) (N = M[n])?"""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tools', '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD', '/home/koteitan/proofs/trio/tmp/claude']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le
import trio
import ytosk_eval as Y
from pv2 import load
def summ(t):
    out = []
    while t != Z:
        out.append((t[0], t[1])); t = t[2]
    return out
def measure(m):
    M = list(map(tuple, m)); cnt = collections.Counter()
    if not M < SRO: return cnt
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt
    C = Ctx(M)
    if not C.ok: return cnt
    r = C.e.par(2, x)
    if r is None: return cnt
    L = x - r
    for n in (2, 3):
        N = trio.expand(M, n); P = trio.expand(M, n - 1)
        CN, CP = Ctx(N), Ctx(P)
        if not (CN.ok and CP.ok): continue
        V = CP.v(r); V2 = CN.v(r + L)
        cnt['frames'] += 1
        cnt['prefix=%s' % (summ(V2)[:len(summ(V))] == summ(V))] += 1
        cnt['V<V2=%s' % lt(V, V2)] += 1
        pv2 = summ(V2)[:len(summ(V))] == summ(V)
        for i in range(r, len(P)):
            j = i
            while j is not None and j > r: j = CP.e.par(1, j)
            if j != r: continue
            a = CP.v(i)
            pa = summ(a)[:len(summ(V))] == summ(V)
            cnt['i: prefV2=%s prefA=%s' % (pv2, pa)] += 1
        sv, s2 = summ(V), summ(V2)
        if s2[:len(sv)] != sv:
            k = 0
            while k < min(len(sv), len(s2)) and sv[k] == s2[k]: k += 1
            cnt['nonprefix: common=%d lenV=%d lenV2=%d' % (min(k, 3), min(len(sv), 4), min(len(s2), 4))] += 1
            cnt['nonprefix: first diff at last summand of V=%s' % (k == len(sv) - 1)] += 1
            if k < len(s2) and k < len(sv):
                a, b = sv[k], s2[k]
                cnt['nonprefix: diff sub %s' % ('eq' if a[0] == b[0] else ('V<V2' if lt(a[0], b[0]) else 'V>V2'))] += 1
            if 'ex' not in cnt and len(M) < 30:
                print('EX', M, r, n, Y.tstr(V), '|', Y.tstr(V2), flush=True)
                cnt['ex'] += 1
    return cnt
if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    sets = [f for f in sets if f.split('/')[-1] in names]
    tot = collections.Counter()
    with Pool(2) as pool:
        for f in sets:
            for c in pool.imap_unordered(measure, load(f), chunksize=200): tot.update(c)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
