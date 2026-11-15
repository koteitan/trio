/-
**The field `VSmallRAll` of `Inv3V3` fails at a standard matrix below SRO, so the 17 order residuals of
`translation_order_res30` cannot all hold (agent QN, 2026-11-15).**

`N` (33 columns) is reached from SRO by 152 expansions (`standard`). Its valuation `σ` (`cons`) violates `VSmallRAll`
at the frame `(4, 11)` (`4 = (1,1,0)` with counted children `[5, 11]`, `11 = (2,2,1)`), at the path level `0` of
column `4` (the frame `(0, 4)` rewrites): the component `G = B + Ω_ω` of the subscript `Sc` of `o(11)`, where
`B = Ω_{ψ_1(Ω_{ω+1})}` is the state before column `11`, is not below `Ω_{Sc}`, not below `B`, and `v(4) = 1` has only the
component `0` at the level `0` (`not_vsmallRAll`).

`N` is a prefix of `M[2]` for the standard matrix `M` (26 columns)
`(0,0,0)(1,1,1)(2,1,1)(3,1,0)(1,1,0)(2,2,1)(3,2,1)(4,1,0)(5,2,1)(6,2,0)(7,3,0)(2,2,1)(3,2,1)(4,0,0)(5,1,1)(6,1,1)(7,1,0)`
`(5,1,0)(6,2,1)(7,2,1)(8,1,0)(9,2,1)(10,2,0)(11,3,0)(6,2,1)(3,2,1)`, a step of type `t = 2` in the configuration qn
(`r = 4`, `q = 11`, `Lc = [5]`). There `T2VRAQNDom` fails: column `17 = (5,1,0)`, a copy of `r` under the bump child
`12` of `q`, has the same first counted child value as `r`, so its argument `B + Ω_ω` is a component of `s′` at the path
level `0` (measured: `agents/…/qn-dom-f/cex_check.py`, `cex_inv.py`).

Consequences (`not_inv3V3`, `res30_hyps_false`): no valuation of `N` has `Inv3V3`; the hypotheses of
`inv3V3_res30` (the 17 order residuals) are jointly inconsistent.
-/
import Ytosk.V3InvRes
import Ytosk.ExpGexp

namespace Ytosk.AQN.Cex
open T
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

def N : Mat := [(0, 0, 0), (1, 1, 1), (2, 1, 1), (3, 1, 0), (1, 1, 0), (2, 2, 1), (3, 2, 1), (4, 1, 0), (5, 2, 1), (6, 2, 0), (7, 3, 0), (2, 2, 1), (3, 2, 1), (4, 0, 0), (5, 1, 1), (6, 1, 1), (7, 1, 0), (5, 1, 0), (6, 2, 1), (7, 2, 1), (8, 1, 0), (9, 2, 1), (10, 2, 0), (11, 3, 0), (6, 2, 1), (3, 2, 0), (4, 3, 1), (5, 3, 1), (6, 1, 0), (7, 2, 1), (8, 2, 0), (9, 3, 0), (4, 3, 1)]
def trace : List Nat := [2, 1, 1, 2, 2, 2, 3, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 0, 1, 1, 1, 2, 0, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 2, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 1, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 1]
def σO : List T := [(psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi z (psi z z z) z) (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) z z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) z z) z), (psi (psi z z z) z z), (psi (psi z z z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi z z z) z) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi z z z) z) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z) (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)) z), (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi (psi z (psi z z z) (psi z z z)) z z), (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z)]
def σV : List T := [z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi z (psi z z z) z), z, (psi (psi z z z) z z), (psi z (psi z z z) z), (psi z z z), (psi z z z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi z z z) z), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi z z z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z), (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)), (psi z z z), (psi z (psi z z z) z), (psi z (psi z z z) z), (psi z (psi z z z) (psi z z z)), (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z))]
/-- The argument of `o(4)`. -/
def Yk : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z))
/-- The subscript of `o(11)`. -/
def Sc : T := (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) z)
/-- The argument of `o(11)`. -/
def Yc : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z)) (psi z (psi z z z) z)) z z))
/-- The component of `Sc` at the level `0` that violates the bound. -/
def G : T := (psi (psi (psi z z z) (psi (psi z (psi z z z) (psi z z z)) z z) z) z (psi (psi z (psi z z z) z) z z))

private theorem std_fold : ∀ (ns : List Nat) (K : Mat), Std K → Std (ns.foldl expand K)
  | [], _, h => h
  | n :: ns, K, h => std_fold ns (expand K n) (Std.exp n h)

/-- `N` is standard: reached from SRO by the expansions of `trace`. -/
theorem standard : Std N := by
  have h : trace.foldl expand SRO = N := by decide
  rw [← h]
  exact std_fold trace SRO Std.sro

def σ : Valn := ⟨fun i => σO.getD i z, fun i => σV.getD i z⟩

theorem cons : Cons N σ := by unfold Cons; decide

theorem ne_sro : N ≠ SRO := by decide

theorem ne_nil : N ≠ [] := by decide

/-- **Any valuation that agrees with `σ` on the columns `0, 1, 4, 5, 11` violates `VSmallRAll N`.** -/
theorem not_vsmallRAll_of_agree {ρ : Valn} (e0 : ρ.v 0 = z) (e1 : ρ.o 1 = σ.o 1) (e4o : ρ.o 4 = psi one Yk z)
    (e4v : ρ.v 4 = one) (e5 : ρ.o 5 = σ.o 5) (e11 : ρ.o 11 = psi Sc Yc z) : ¬ VSmallRAll N ρ := by
  intro h
  have hcl0 : CL N 0 = [1] ++ 4 :: [] := by decide
  have hcl4 : CL N 4 = [5] ++ 11 :: [] := by decide
  have hp : PathLvAll N ρ 4 z := by
    have hp0 := PathLvAll.top (M := N) (ρ := ρ) (k := 0) (c := 4) (Lc := [1]) (R := []) (s := one) (y := Yk)
      hcl0 e4o (by rw [e0]; simp only [List.map, e1]; decide)
    rwa [e0] at hp0
  have hG := h 4 11 [5] [] Sc Yc hcl4 e11 (by rw [e4v]; simp only [List.map, e5]; decide) (by decide) z
    (Or.inr hp) (by rw [e4v]; decide) G (by decide)
  rw [e4v] at hG
  simp only [List.map, e5] at hG
  exact absurd hG (by decide)

/-- **`VSmallRAll` fails at the standard matrix `N`.** -/
theorem not_vsmallRAll : ¬ VSmallRAll N σ :=
  not_vsmallRAll_of_agree (by decide) rfl (by decide) (by decide) rfl (by decide)

/-- **No valuation of the standard matrix `N` has `Inv3V3`.** -/
theorem not_inv3V3 : ¬ ∃ ρ rk, WfExQ1.Inv3V3 N ρ rk := by
  rintro ⟨ρ, rk, I⟩
  have hag := agree_of_cons I.cons cons I.rank
  exact not_vsmallRAll_of_agree ((hag 0 (by decide)).2.trans (by decide)) (hag 1 (by decide)).1
    ((hag 4 (by decide)).1.trans (by decide)) ((hag 4 (by decide)).2.trans (by decide)) (hag 5 (by decide)).1
    ((hag 11 (by decide)).1.trans (by decide)) I.vra

end Ytosk.AQN.Cex

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- **The 17 order residuals of `translation_order_res30` are jointly inconsistent**: with them every standard matrix
would have `Inv3V3` (`inv3V3_res30`), and `Ytosk.AQN.Cex.N` has none. -/
theorem _root_.Ytosk.AQN.Cex.res30_hyps_false (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M)) : False :=
  Ytosk.AQN.Cex.not_inv3V3
    (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
      Ytosk.AQN.Cex.N Ytosk.AQN.Cex.standard Ytosk.AQN.Cex.ne_sro Ytosk.AQN.Cex.ne_nil)

end Ytosk.V3Main.SeedPF

#print axioms Ytosk.AQN.Cex.standard
#print axioms Ytosk.AQN.Cex.cons
#print axioms Ytosk.AQN.Cex.not_vsmallRAll
#print axioms Ytosk.AQN.Cex.not_inv3V3
#print axioms Ytosk.AQN.Cex.res30_hyps_false
