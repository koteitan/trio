"""QRNoSwitchC (V3QRNoSwitchC.lean) at B' > 0 trigger qr frames: candidate split (2026-11-13).
 (i)   L' = [d], B' = o(d) = psi_{v(d)}(0)
 (ii)  head(y) has subscript v(d)            (y = arg of o_M(c))
 (iii) head(y') has subscript v(d) and (its argument != 0 or y' has a second summand)   (y' = arg of o_T(c))
 source: e = first counted child of c in M; head(y) == o_M(e)?, v(e) == v(d)?, v_T(e) == v_M(e)?, o_T(e) == o_M(e)?
Usage: nice -n 15 python3 measure_qrc.py [set names...]   (default: all 86 sets, small first)"""
import sys, json, collections, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, lt, sumN, spa
import ytosk_eval as Y
from pv2 import load

def head(t): return None if t == Z else (t[0], t[1], Z)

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
    if not cl or len(cl) < 2 or cl[-1] != x: return cnt, ex
    c = cl[-2]; oM = C.o(c); a = C.v(r); Lp = cl[:-2]
    Bp = spa(a, sumN([C.o(d) for d in Lp]))
    if Bp == Z or not (lt(Bp, oM[1]) and lt((a, Z, Z), (oM[0], oM[1], Z))): return cnt, ex
    T = Ctx(M[:-1])
    if not T.ok: return cnt, ex
    oT = T.o(c); y, y2 = oM[1], oT[1]
    cnt['cases'] += 1
    d = Lp[-1]
    vd = C.v(d)
    ok1 = len(Lp) == 1 and Bp == C.o(d) and C.o(d)[1] == Z
    ok2 = y != Z and y[0] == vd
    ok3 = y2 != Z and y2[0] == vd and (y2[1] != Z or y2[2] != Z)
    for k, v in (('i', ok1), ('ii', ok2), ('iii', ok3), ('Blt_y2', lt(Bp, y2)), ('oT==oM', oT == oM)):
        cnt['%s=%s' % (k, v)] += 1
    ux = C.upg(x - 1)
    cnt['upg(x-1)=%s oT==oM=%s' % ('none' if ux is None else 'some', oT == oM)] += 1
    if ux is None:
        cnt['upgnone: all_o_agree=%s' % all(T.o(i) == C.o(i) and T.v(i) == C.v(i) for i in range(x))] += 1
    clc = C.CL(c)
    if clc:
        e = clc[0]
        cnt['src.head_y==o(e)=%s' % (head(y) == C.o(e))] += 1
        cnt['src.v(e)==v(d)=%s' % (C.v(e) == vd)] += 1
        cnt['src.vT(e)==vM(e)=%s' % (T.v(e) == C.v(e))] += 1
        cnt['src.oT(e)==oM(e)=%s' % (T.o(e) == C.o(e))] += 1
        cnt['src.e_is_last_of_c=%s' % (e == C.ch(c)[-1])] += 1
    for k, v in (('i', ok1), ('ii', ok2), ('iii', ok3)):
        if not v:
            key = 'fail_' + k
            if key not in ex or len(M) < len(ex[key]['matrix']):
                ex[key] = dict(matrix=''.join('(%d,%d,%d)' % t for t in M), r=r, c=c, L=Lp,
                               B=Y.tstr(Bp), y=Y.tstr(y), y2=Y.tstr(y2), vd=Y.tstr(vd))
    return cnt, ex

if __name__ == '__main__':
    from multiprocessing import Pool
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1] in names]
    sets.sort(key=os.path.getsize)
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            for c, e in pool.imap_unordered(measure, load(f), chunksize=200):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or len(v['matrix']) < len(exs[k]['matrix']): exs[k] = v
            print(f.split('/')[-1], json.dumps(dict(sorted(tot.items()))), flush=True)
            for k, v in exs.items(): print('  EX', k, json.dumps(v), flush=True)
    print('FINAL', json.dumps(dict(sorted(tot.items()))))
    for k, v in exs.items(): print('EX', k, json.dumps(v))
