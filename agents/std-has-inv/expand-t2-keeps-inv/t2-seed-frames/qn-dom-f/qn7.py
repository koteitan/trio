"""Would an untriggered form of VSmallRAll hold at every frame?  (2026-11-15, agent QN; knowledge for qn-corner-v.)

T2VRAQNDom is, up to the term lemmas of V3AQNTerm, the conclusion of VSmallRAll of M at the frame (r, Lc, q) without the
trigger premise (o_M(q) = Omega_{v(q)} has argument 0, so the frame does not rewrite).  Measured here, at every frame
(k, Lc, c) of every matrix below SRO (c a counted child of k, o(c) = psi_s(y), pre = the state before c, a = v(k)),
at every level u of k (a and the path levels) with u <= a, for every g in comps(u, s):
     g <= Omega_s  or  g <= pre  or  below a component of a at u
  UT.leaf : the frames with y = 0 that do not rewrite
  UT.other: the other frames that do not rewrite
  TR      : the frames that rewrite with hi(y) != 0 (this is VSmallRAll itself, for comparison)
  TR.hi0  : the frames that rewrite with hi(y) = 0
All four together are VSmallRU of V3AQNUntrig.lean.
  FU.<class> : at the frames with Lc != [], at every cut u <= a (the subscripts occurring in a, s, pre), for every g in comps(u, s):
     g = 0  or  g <= pre  or  g <= Omega_s  or  below a component of pre at u  or  below a component of a at u
     (the bound of T2SeedQNDomF with the subscript s of the child; FDomU of V3AQNUntrigF.lean)
usage: CAP=6000 python3 qn7.py SETNAME...   (no names: all sets below 100 MB)"""
import sys, json, collections, os, random
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD']:
    sys.path.insert(0, p)
from probe_inv2 import SRO
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN, levels, split, succ
from vracopy import frames
import ytosk_eval as Y
from pv2 import load
def mstr(M): return ''.join('(%d,%d,%d)' % tuple(c) for c in M)
def measure(matrix):
    M = [tuple(c) for c in matrix]; cnt = collections.Counter(); ex = {}
    def keep(key, info):
        if key not in ex or len(M) < ex[key][0]: ex[key] = (len(M), mstr(M), info)
    if not M < SRO or len(M) < 2: return cnt, ex
    C = Ctx(M)
    if not C.ok: return cnt, ex
    fM, pM = frames(C)
    for k in range(len(M)):
        cl = C.CL(k); a = C.v(k)
        for idx, c in enumerate(cl):
            s, y, _ = C.o(c)
            B = C.pre(k, cl[:idx])
            trig = lt(B, y) and lt((a, Z, Z), (s, y, Z))
            hi0 = split(y, (succ(s), Z, Z))[0] == Z
            key = ('TR.hi0' if hi0 else 'TR') if trig else ('UT.leaf' if y == Z else 'UT.other')
            ok = True
            for u in pM[k] | {a}:
                if lt(a, u): continue
                cv = comps(u, a)
                for g in comps(u, s):
                    if not (le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in cv)):
                        ok = False
                        keep(key + ' FAIL', dict(k=k, c=c, u=Y.tstr(u), g=Y.tstr(g), s=Y.tstr(s), pre=Y.tstr(B), a=Y.tstr(a)))
            cnt['%s.%s' % (key, 'ok' if ok else 'FAIL')] += 1
            # FU: the bound of T2SeedQNDomF for the subscript s at every cut u <= a, at the frames with Lc != []
            if idx > 0:
                us = set([Z, a]); levels(a, us); levels(s, us); levels(B, us)
                okf = True
                for u in us:
                    if lt(a, u): continue
                    cv = comps(u, a); cb = comps(u, B)
                    for g in comps(u, s):
                        if not (g == Z or le(g, B) or le(g, (s, Z, Z)) or any(le(g, d) for d in cb) or any(le(g, d) for d in cv)):
                            okf = False
                            keep('FU.' + key + ' FAIL', dict(k=k, c=c, u=Y.tstr(u), g=Y.tstr(g), s=Y.tstr(s), pre=Y.tstr(B), a=Y.tstr(a)))
                cnt['FU.%s.%s' % (key, 'ok' if okf else 'FAIL')] += 1
    return cnt, ex
if __name__ == '__main__':
    from multiprocessing import Pool
    CAP = int(os.environ.get('CAP', '0'))
    sets = json.load(open('/home/koteitan/proofs/trio/tmp/codex/inv3v3_inputs_sets_20261101.json'))
    names = sys.argv[1:]
    if names: sets = [f for f in sets if f.split('/')[-1][:-4] in names]
    else: sets = [f for f in sets if os.path.getsize(f) < 100e6]
    tot = collections.Counter(); exs = {}
    with Pool(2) as pool:
        for f in sets:
            data = load(f)
            if CAP and len(data) > CAP:
                random.seed(11); data = random.sample(list(data), CAP)
            for c, e in pool.imap_unordered(measure, data, chunksize=100):
                tot.update(c)
                for k, v in e.items():
                    if k not in exs or v[0] < exs[k][0]: exs[k] = v
            print(f.split('/')[-1], len(data), json.dumps(dict(tot)), flush=True)
            del data
    print('FINAL')
    for k, v in sorted(tot.items()): print(v, k)
    for k, v in sorted(exs.items()): print('EX', k, v)
