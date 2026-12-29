import Inverse.VaultReturnRowGap

/-! # Decreasing powers for all bump children of a single column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace BumpAt

theorem row_le (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk y) (sharp : Sharp M rk (rk false y))
    (hd : Under M y d) (hj : Under M y j) (hle : d ≤ j) :
    sumN (rowAt M j) ≤ sumN (rowAt M d) := by
  rcases lt_or_eq_of_le hle with hlt|rfl
  case inr => exact le_rfl
  have := H.len
  have := (mem_children hj.1).2
  have hL := v.row H hv h hh hd
  have hR := v.row H hv h hh hj
  by_cases he : EqBlock M d j (M.length-j)
  · have ins := overlap_insert hd.1 hj.1 hlt he
    have right := ins.kids (le_refl d)
    rw [show shk d (j-d) d = j by rw [shk,if_pos le_rfl];omega] at right
    obtain ⟨L,left,_⟩ := RowCut.kids M d (d+(M.length-j))
    unfold rowAt at hL hR ⊢
    rw [right,List.map_map] at hR ⊢
    rw [left,List.map_append] at hL ⊢
    apply RowCut.extend hL.1 hR
    intro k hk
    obtain ⟨hdk,hl⟩ := mem_children hk
    rw [List.length_take] at hl
    rw [children_take,List.mem_filter] at hk
    have e := insert_eq H.std hv (by omega) ins hdk.le (by omega)
    simp only [Function.comp_apply,shk,if_pos hdk.le]
    rw [← e.1]
    exact (prior_le H.std hv (by omega) (by omega : d+(M.length-j) ≤ p) (by omega)).trans
      ((grow H h hh (by omega : k < p)).1 ((v.rank h hd hk.1).trans v.small))
  obtain ⟨t,g⟩ := gap H.std hd.1 hj.1 hlt he
  have := g.size
  have ht : 0 < t := by
    apply g.lower
    intro u hu
    obtain rfl : u = 0 := by omega
    exact hd.2.trans hj.2.symm
  have win := siblings_split H.std hv hd.1 hj.1 g ht
  have hor := RowCut.at_end H.std win (s:=0) ht H hv h hh v hj sharp (valuation M).o
  have bound : sumN (rowAt M j) ≤ sumN ((children (M.take (d+t+1)) d).map (valuation M).o) := by
    refine (hor ?_ ?_).1
    · intro a ha
      rw [children_take,List.mem_filter] at ha
      have ha' : a < d+t+1 := of_decide_eq_true ha.2
      refine ⟨hL.1 _ (List.mem_map_of_mem ha.1),?_⟩
      exact (prior_le H.std hv ha' (by omega : d+t+1 ≤ p) (by omega)).trans
        ((grow H h hh (by omega : a < p)).1 ((v.rank h hd ha.1).trans v.small))
    intro ha
    exact ⟨grand_zero H.std hd.1 hd.2 ha,fun _ hk lt => v.lower_label H h hh hd ha hj hk lt⟩
  apply bound.trans
  rw [children_take]
  exact AT0.sumN_children_prefix_le _ _ _ _
    (fun _ ha => (hL.1 _ (List.mem_map_of_mem ha)).1)

def bumps (M : Mat) (y : Nat) :=
  (children M y).filter fun c => decide (col M c = bump M y)

theorem mem_bumps : c ∈ bumps M y ↔ Under M y c := by
  simp [bumps,Under]

def term (M : Mat) (c : Nat) := power (rowAt M c)

theorem terms (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk y) (sharp : Sharp M rk (rk false y)) :
    Row ((bumps M y).map (term M)) := by
  constructor
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    exact power_single (v.row H hv h hh (mem_bumps.mp hc)).1
  rw [List.pairwise_map]
  have sorted : (bumps M y).Pairwise (· < ·) := (children_sorted M y).filter _
  apply sorted.imp_of_mem
  intro d j hd hj lt
  have hc := mem_bumps.mp hd
  have hb := mem_bumps.mp hj
  exact omega_le_omegaO (isOT_sumN _ (fun _ ht => ((v.row H hv h hh hb).1 _ ht).1))
    (isOT_sumN _ (fun _ ht => ((v.row H hv h hh hc).1 _ ht).1))
    (v.row_le H hv h hh sharp hc hb lt.le)

#print axioms row_le
#print axioms terms
end BumpAt
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
