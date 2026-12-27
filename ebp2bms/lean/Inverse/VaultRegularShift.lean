import Inverse.VaultOrderMatching
import Ytosk.V3Good3N

/-! # The copied list of child outputs needs only the original Good3 -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

include h

theorem shift (hg : Good3 M (valuation M)) (hn : 2 ≤ n) (ha : k < (n-1)*L) :
    cvals (expand M n) (valuation (expand M n)) (r+L+k) =
    cvals (expand M (n-1)) (valuation (expand M (n-1))) (r+k) := by
  rw [h.step,h.step]
  let P := TRIO.gexp M r L d 0 (n-1)
  have S := h.inv
  have hn' := h.standard_step n
  have hp' := h.standard_step (n-1)
  obtain ⟨_,R⟩ := rk_std hn'.1 hn'.2
  have hl := h.pos
  have he := hnd_t1 h.len hl h.anc h.delta S.r0p S.z2 S.sibDec S.z1c S.uat S.uab h.par h.zero
  have hv := copy_vals_t1 h.len hl h.anc h.delta hn S.r0p S.z2 S.sibDec S.z1c S.uat S.uab
    h.par h.zero (consistent hn'.1 hn'.2) R (consistent hp'.1 hp'.2) (by
      intro g hg' a ha' hr
      rw [← (unaffected h (h.before hn) (by omega : g < r+L)).2 (he n hn g hg' a ha' hr)]
      by_cases h2 : n = 2
      · subst n
        simp only [show 2-1=1 by rfl,one_mul,gexp_one_eq h.len] at ha' hr ⊢
        have hs := Sibling.take (i:=r+L) h.std
        obtain ⟨_,hrk⟩ := rk_std hs.1 hs.2
        exact base_v_read h.len S.r0p S.z2 S.sibDec S.z1c S.uat S.uab (consistent h.std.1 h.std.2)
          hg (consistent hs.1 hs.2) hrk hg' ha' hr
      exact (unaffected h (h.before (show 2 ≤ n-1 by omega)) (by omega : g < r+L)).2
        (he n hn g hg' a ha' hr))
  unfold cvals
  rw [children_shift h.len hl h.anc h.delta hn ha,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := mem_children hj
  rw [len_P h.len] at hj'
  have hu := cnt_copy h.len hl h.anc h.delta hn h.track h.height (ρ:=valuation M)
    (ρP:=valuation P) (Z:=fun _ => z) ha hj
  rw [← hu]
  apply cnt_eq_of Iff.rfl
  rw [glueZ_o_ge _ _ _ (by dsimp;omega)]
  have ht := (hv (j-r) (by omega)).1
  rw [show r+L+(j-r) = j+L by omega,show r+(j-r)=j by omega] at ht
  simpa [shiftV,P] using ht

#print axioms shift

end Ytosk.Inverse.Regularity

