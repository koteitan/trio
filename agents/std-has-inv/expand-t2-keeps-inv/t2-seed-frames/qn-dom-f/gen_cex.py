"""Generate the Lean counterexample V3AQNCex.lean: a standard matrix N (reached from SRO by a trace of expansions) whose
valuation violates VSmallRAll at a frame (k, c) at the path level v(k0) of k (k0 = P_0(k)).
usage: python3 gen_cex.py '(0,0,0)...' > .../V3AQNCex.lean     (the matrix must violate VSmallRAll; see cex_inv.py)"""
import sys, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfSib']:
    sys.path.insert(0, p)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, split, succ
from vracopy import frames
import ytosk_eval as Y
from reach0 import reach, parse
def L(t):
    if not t: return 'z'
    return '(psi %s %s %s)' % (L(t[0]), L(t[1]), L(t[2]))
def info(M):
    C = Ctx(M); assert C.ok
    fM, pM = frames(C)
    for k in range(len(M)):
        cl = C.CL(k); a = C.v(k)
        for idx, c in enumerate(cl):
            B = C.pre(k, cl[:idx]); s, y, _ = C.o(c)
            if not (lt(B, y) and lt((a, Z, Z), (s, y, Z))): continue
            if split(y, (succ(s), Z, Z))[0] == Z: continue
            for u in pM[k] | {a}:
                if lt(a, u): continue
                ca = comps(u, a)
                for g in comps(u, s):
                    if not (le(g, (s, Z, Z)) or le(g, B) or any(le(g, d) for d in ca)):
                        return C, k, c, cl[:idx], cl[idx + 1:], u, g
    return None
if __name__ == '__main__':
    M = parse(sys.argv[1])
    C, k, c, Lc, R, u, g = info(M)
    k0 = C.e.par(0, k); cl0 = C.CL(k0); i0 = cl0.index(k)
    assert u == C.v(k0), 'the level is not v(P_0 k)'
    assert u == Z
    tr = reach(M); assert tr is not None
    sk, yk, _ = C.o(k); sc, yc, _ = C.o(c)
    used = sorted(set([k0, k, c] + Lc + cl0[:i0]))
    print(dict(k=k, c=c, Lc=Lc, R=R, k0=k0, Lc0=cl0[:i0], R0=cl0[i0 + 1:], u=Y.tstr(u), g=Y.tstr(g), used=used, trace=len(tr)), file=sys.stderr)
    out = []
    out.append('def N : Mat := [' + ', '.join('(%d, %d, %d)' % t for t in M) + ']')
    out.append('def trace : List Nat := [' + ', '.join(map(str, tr)) + ']')
    out.append('def σO : List T := [' + ', '.join(L(C.o(i)) for i in range(len(M))) + ']')
    out.append('def σV : List T := [' + ', '.join(L(C.v(i)) for i in range(len(M))) + ']')
    out.append('/-- The argument of `o(%d)`. -/\ndef Yk : T := %s' % (k, L(yk)))
    out.append('/-- The subscript of `o(%d)`. -/\ndef Sc : T := %s' % (c, L(sc)))
    out.append('/-- The argument of `o(%d)`. -/\ndef Yc : T := %s' % (c, L(yc)))
    out.append('/-- The component of `Sc` at the level `0` that violates the bound. -/\ndef G : T := %s' % L(g))
    print('\n'.join(out))
    print('-- k=%d c=%d Lc=%s R=%s k0=%d Lc0=%s R0=%s vk=%s' % (k, c, Lc, R, k0, cl0[:i0], cl0[i0 + 1:], L(C.v(k))))
