import Inverse.VaultLocalResidual
import Ytosk.V3BaseDrop
import Ytosk.V3QRSmall

/-! # Seed of row one after removing the last column -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

open WfQrL4 V3Main.SeedPF

theorem at_two (hg : Good3 M (valuation M)) :
    (valuation (expand M 2)).o (r+L) = (valuation (M.take (r+L))).o r := by
  have I := h.inv
  have hl := h.len
  have hc := consistent h.std.1 h.std.2
  have hs := Sibling.take (i:=r+L) h.std
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have hx := h.splice (le_refl 2) (σ:=valuation M) (fun i hi => hc i (by omega)) (by
    simp only [show 2-1 = 1 by rfl,one_mul,gexp_one_eq h.len]
    intro g hg' a ha he
    exact base_v_read h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc hg
      (consistent hs.1 hs.2) hr hg' ha he)
  rw [h.step,hx,show 2-1 = 1 by rfl,gexp_one_eq h.len]

theorem lower_root (hq : par M 0 (r+L) = some r) : entry M 2 r = 0 := by
  have hz := h.inv.z2 r
  by_contra hn
  have hc : r+L ∈ children M r := mem_children_iff.mpr ⟨by have := h.len;omega,hq⟩
  have := h.inv.z1c r (r+L) (by omega) hc
  have := par1_entry_lt h.par
  omega

theorem preserved (hq : par M 0 (r+L) = some r) (hj : j ∈ children M i) (hl : j < r+L) :
    Counted (M.take (r+L)) i j ↔ Counted M i j := by
  have hi := (mem_children hj).1.trans hl
  have I := h.inv
  refine ⟨hcnt_t1 h.len I.r0p I.z2 I.sibDec I.z1c I.uat i j hi
    (by rw [children_take];simp [hl,hj]),?_⟩
  by_cases he : j = r
  · subst j
    apply (counted_iff_of_cnt (N:=M.take (r+L)) (M:=M) (i:=i) (c:=r) (by
      intro ρ
      rw [Lift.clean (show entry (M.take (r+L)) 2 r = 0 by rw [entry_take M 2 hl,lower_root h hq]),
        Lift.clean (lower_root h hq)])).mpr
  exact cnt_take_of_M h.len hi hl (fun hc => he (Option.some.inj ((mem_children_iff.mp hc).2.symm.trans hq)))

theorem dependency (hq : par M 0 (r+L) = some r) (hu : upg M (r+L-1) = none)
    {b : Bool} (hc : ChgX M (r+L) b i) : DepX M (r+L) b i := by
  induction hc with
  | leaf => exact .leaf
  | supg he => exact (he hu).elim
  | scnt hm hl he => exact (he (preserved h hq hm hl)).elim
  | snb _ _ _ he =>
    have ht : entry M 2 (r+L) = 1 := e2_of_col he
    rw [h.zero] at ht
    contradiction
  | ochild hc hb he _ ih => exact .ochild hc hb he ih
  | ov _ ih => exact .ov ih
  | vpar he hp _ ih => exact .vpar he hp ih
  | vupg he hz hp _ ih => exact .vupg he hz hp ih
  | vbump he hz hc hb hk _ ih => exact .vbump he hz hc hb hk ih

#print axioms at_two
#print axioms dependency
end Local
end Ytosk.Inverse.Pivot
