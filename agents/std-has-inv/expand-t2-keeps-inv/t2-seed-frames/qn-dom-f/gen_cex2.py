"""Generate V3AQNCexQN.lean: the statements T2VRAQNDom and T2SeedQNDomF fail at standard matrices in the configuration qn
(with the valuation that satisfies the evaluation equations).
usage: python3 gen_cex2.py > .../V3AQNCexQN.lean"""
import sys, os
for p in ['/home/koteitan/proofs/trio/tmp/claude', '/home/koteitan/proofs/trio/tools',
          '/home/koteitan/proofs/trio/tmp/ytosk-handoff/probes/t2-1016b',
          '/home/koteitan/proofs/trio/tmp/wf/WfDrE', '/home/koteitan/proofs/trio/tmp/wf/WfInvD',
          '/home/koteitan/proofs/trio/tmp/wf/WfSib']:
    sys.path.insert(0, p)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from probe_inv3_prefix import Ctx, Z, ONE, lt, le, comps, spa, sumN
from vracopy import frames
import ytosk_eval as Y
from reach0 import reach, parse
def L(t):
    if not t: return 'z'
    return '(psi %s %s %s)' % (L(t[0]), L(t[1]), L(t[2]))
def par(M, row, i):
    if row == 0:
        q = i - 1
        while q >= 0 and not M[q][0] < M[i][0]: q -= 1
        return q if q >= 0 else None
    q = par(M, row - 1, i)
    while q is not None and not M[q][row] < M[i][row]: q = par(M, row - 1, q)
    return q
def data(s):
    M = parse(s); x = len(M) - 1
    r = par(M, 2, x); q = par(M, 0, x)
    C = Ctx(M); assert C.ok
    cl = C.CL(r); assert cl[-1] == q
    Lc = cl[:-1]; V = C.v(r)
    W0 = sumN([ONE] + [C.bumpTerm(q, d) for d in C.ch(q) if d < x])
    S = Y.add(V, Y.omega(W0)); B = spa(V, sumN([C.o(d) for d in Lc]))
    tr = reach(M); assert tr is not None
    return M, x, r, q, Lc, C, V, S, B, tr
def common(name, M, C, tr):
    out = ['namespace %s' % name, '']
    out.append('def M : Mat := [' + ', '.join('(%d, %d, %d)' % t for t in M) + ']')
    out.append('def trace : List Nat := [' + ', '.join(map(str, tr)) + ']')
    out.append('def σO : List T := [' + ', '.join(L(C.o(i)) for i in range(len(M))) + ']')
    out.append('def σV : List T := [' + ', '.join(L(C.v(i)) for i in range(len(M))) + ']')
    out.append('''
/-- `M` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std M := by
  have h : trace.foldl expand SRO = M := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

def σ : Valn := ⟨fun i => σO.getD i z, fun i => σV.getD i z⟩

theorem cons : Cons M σ := by unfold Cons; decide
''')
    return out
if __name__ == '__main__':
    A = '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,1)'
    Bm = '(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,1)(3,1,0)(1,1,1)(2,1,0)(3,2,1)(4,2,1)(5,1,0)(6,2,1)(7,1,0)(8,2,1)(5,0,0)(3,2,1)(4,2,1)(5,0,0)(6,1,1)(7,1,1)(8,1,0)(6,1,1)(7,1,1)(4,2,1)'
    print('''/-
**`T2VRAQNDom` and `T2SeedQNDomF` fail at standard matrices in the configuration qn (agent QN, 2026-11-15).**

`CexV.M` (26 columns) and `CexF.M` (25 columns) are standard (reached from SRO by expansions), their last column has
row 2 = 1, `r = P_2(x)`, `q = P_0(x) ≠ r`, `CL M r = Lc ++ [q]` with `Lc ≠ []`, and `σ` satisfies the evaluation equations.
- `CexV.not_t2VRAQNDom`: at the path level `0` of `r` the component `B + Ω_ω` of `s′` escapes the three bounds.
- `CexF.not_t2SeedQNDomF`: at the cut `0` (below every level of `r`) a component of `s′` escapes the five bounds.
The step context `StepCtx3` of the residuals is not proved for these matrices here; that the residuals of
`translation_order_res30` cannot all hold is `Ytosk.AQN.Cex.res30_hyps_false` (`V3AQNCex.lean`).
-/
import Ytosk.V3AQNPath
import Ytosk.ExpGexp

namespace Ytosk.AQN
open T V3Main V3Main.SeedPF
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem std_fold : ∀ (ns : List Nat) (K : Mat), Std K → Std (ns.foldl expand K)
  | [], _, h => h
  | n :: ns, K, h => std_fold ns (expand K n) (Std.exp n h)
''')
    # ---- V ----
    M, x, r, q, Lc, C, V, S, B, tr = data(A)
    fM, pM = frames(C)
    k0 = C.e.par(0, r); cl0 = C.CL(k0); i0 = cl0.index(r)
    assert cl0[i0 + 1:] == [] and C.v(k0) == Z and Z in pM[r]
    g = [g for g in comps(Z, S) if not (le(g, (S, Z, Z)) or le(g, B) or any(le(g, d) for d in comps(Z, V)))][0]
    sr, yr, _ = C.o(r)
    out = common('CexV', M, C, tr)
    out.append('''/-- The configuration qn: `x = %d` is the last column, `r = %d`, `q = %d`, `Lc = %s`. -/
theorem config : %d + %d + 1 = M.length ∧ par M 2 (%d + %d) = some %d ∧ par M 0 (%d + %d) = some %d ∧
    CL M %d = %s ++ [%d] := by decide

/-- The component of `s′` at the level `0` that escapes the bounds. -/
def G : T := %s

/-- **`T2VRAQNDom` fails at the standard matrix `M`** (at the path level `0` of `r`). -/
theorem not_t2VRAQNDom : ¬ T2VRAQNDom M σ %d %d %d %s := by
  intro h
  have hp : PathLvAll M σ %d z :=
    PathLvAll.top (M := M) (ρ := σ) (k := %d) (c := %d) (Lc := %s) (R := []) (s := %s) (y := %s)
      (by decide) (by decide) (by decide)
  exact absurd (h z (Or.inr hp) (by decide) G (by decide)) (by decide)

end CexV
''' % (x, r, q, Lc, r, x - r, r, x - r, r, r, x - r, q, r, Lc, q, L(g), r, x - r, q, Lc, r, k0, r, cl0[:i0], L(sr), L(yr)))
    print('\n'.join(out))
    # ---- F ----
    M, x, r, q, Lc, C, V, S, B, tr = data(Bm)
    g = [g for g in comps(Z, S) if not (g == Z or le(g, B) or le(g, (S, Z, Z)) or any(le(g, d) for d in comps(Z, B)) or any(le(g, d) for d in comps(Z, V)))][0]
    out = common('CexF', M, C, tr)
    out.append('''/-- The configuration qn: `x = %d` is the last column, `r = %d`, `q = %d`, `Lc = %s`. -/
theorem config : %d + %d + 1 = M.length ∧ par M 2 (%d + %d) = some %d ∧ par M 0 (%d + %d) = some %d ∧
    CL M %d = %s ++ [%d] := by decide

/-- The component of `s′` at the cut `0` that escapes the bounds. -/
def G : T := %s

/-- **`T2SeedQNDomF` fails at the standard matrix `M`** (at the cut `0`). -/
theorem not_t2SeedQNDomF : ¬ T2SeedQNDomF M σ %d %d %d %s := by
  intro h
  exact absurd (h (by decide) z (by decide) G (by decide)) (by decide)

end CexF
''' % (x, r, q, Lc, r, x - r, r, x - r, r, r, x - r, q, r, Lc, q, L(g), r, x - r, q, Lc))
    print('\n'.join(out))
    print('''#print axioms CexV.standard
#print axioms CexV.cons
#print axioms CexV.not_t2VRAQNDom
#print axioms CexF.standard
#print axioms CexF.cons
#print axioms CexF.not_t2SeedQNDomF

end Ytosk.AQN''')
