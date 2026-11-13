"""QRNoSwitch: shape of d (the counted sibling before c, L' = [d]) at B' > 0 trigger qr frames (2026-11-14).
EqSibUpg shape: subT(d) = [d, d+1, d+2], d+1 = bump child of d, d+2 a leaf child of d+1, upg(d+2) = c, c = d+3.
Then check v(d+2) == v(c), B' == o(d) == psi(v(d), 0)."""
import sys, json, collections
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, le, sumN, spa
import ytosk_eval as Y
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
    x = len(M) - 1
    if x < 1 or M[x][2] == 0: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    r = C.e.par(2, x)
    if r is None or C.e.par(0, x) != r: return cnt, ex
    if any(C.upg(i) == x for i in range(x)): return cnt, ex
    cl = C.CL(r)
    if not cl or len(cl) < 3 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r); d = cl[-3]
    Bp = spa(a, sumN([C.o(dd) for dd in cl[:-2]]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    kind = 'D' if C.upg(x - 1) is not None else 'none'
    cnt[kind + ' cases'] += 1
    st = subt(M, d)
    eq = (st == [d, d + 1, d + 2] and M[d + 1] == C.e.bump(d) and C.e.par(0, d + 2) == d + 1 and not C.ch(d + 2)
          and C.upg(d + 2) == c and c == d + 3)
    cnt[kind + ' EqSibUpg shape=%s' % eq] += 1
    cnt[kind + ' adjacent d,c=%s' % (C.ch(r)[C.ch(r).index(d) + 1] == c)] += 1
    if eq:
        cnt[kind + ' v(d+2)==v(c)=%s' % (C.v(d + 2) == C.v(c))] += 1
    else:
        k = kind + 'noshape'
        if k not in ex or len(M) < len(ex[k][0]):
            ex[k] = (''.join('(%d,%d,%d)' % t for t in M), 'r', r, 'd', d, 'c', c, 'subT(d)', st)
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
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, v)
