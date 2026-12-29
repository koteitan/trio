import Inverse.VaultReturnLowRow

/-! # The reversal descends to a previously present grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt
namespace LowFrame
variable (f : LowFrame M p n rk x b a r u m)
include f

theorem gain (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (sharp : Sharp M rk (rk false (a+m))) :
    GrandGain M x b a u m := by
  by_contra none
  have := f.inside
  have := f.len
  have al := f.gap.size
  obtain ⟨pl,pr,le,inc⟩ := f.weights H.std hv h hr f.source f.target f.len f.size al f.base
  obtain ⟨left,right⟩ := f.common H.std hv
  obtain ⟨L,el⟩ := bumps_extend (by omega : x+m < x+u) (M.take b)
  rw [List.take_take,min_eq_left f.len.le,left] at el
  obtain ⟨R,er⟩ := bumps_extend (by omega : a+m < a+u) M
  rw [right] at er
  have sl : ∀ t ∈ one :: (bumps (M.take b) (x+m)).map (term (M.take b)), Single t := by
    have ht := pl.terms
    rw [RowsAt,blocks,List.map_map] at ht
    exact ht
  have sr := f.rank.terms H hv h hh sharp
  have ot := isOT_sumN _ (fun _ he => (sl _ he).1)
  have ot' : ∀ t ∈ one :: (bumps M (a+m)).map (term M), Single t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rfl,z,z,rfl⟩
    exact sr.1 _ ht
  have bound := isOT_sumN _ (fun _ ht => (ot' _ ht).1)
  have same (c) (hc : c ∈ children (M.take (x+u)) (x+m)) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take (a+u))).o (k+(a-x)) := by
    apply (f.row_order H hv h hh hc none).2
    by_contra! lt
    apply le.not_gt
    rw [weight_formula,weight_formula]
    apply omega_lt_omega bound ot
    rw [el,List.map_append] at sl ⊢
    rw [er,List.map_append,List.map_map] at sr ⊢
    exact leading_one sl sr (fun _ he => (f.row_order H hv h hh he none).1) ⟨_,hc,lt⟩
  have no : ¬ New M (a+m) (a+u) := by
    intro new
    obtain ⟨c,hc,path⟩ := f.active H.std new
    exact (same _ hc).1 path
  apply inc.ne
  apply congrArg weight
  unfold RowsAt
  rw [unchanged no (by omega)]
  change (bumps (M.take (a+u)) (a+m)).map _ = (bumps (M.take (a+u)) (a+m)).map _
  apply List.map_congr_left
  intro z hz
  rw [right] at hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  rw [f.row hc,List.map_map,List.map_map]
  exact List.map_congr_left (fun k hk => ((same _ hc).2 _ hk).symm)
end LowFrame


#print axioms LowFrame.gain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
