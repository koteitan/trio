import Inverse.VaultReturnTwoTargets

/-! # How a hidden child first contributes to the argument -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Revealed
variable (v : Revealed M d j t s c)
include v

theorem top_change (g : Chain M d j t) :
    topped (M.take (d+t)) c = true ∧ topped (M.take (d+t+1)) c ≠ true := by
  obtain ⟨hu,ht⟩ := v.toRaisedAt.unseen g.std v.old v.hidden
  have cnt : Counted (M.take (d+t+1)) (d+s) c := of_decide_eq_true (List.mem_filter.mp v.appears).2
  have := (mem_children v.child).1
  have := g.before
  have := g.size
  have := v.old
  exact ⟨ht,fun he => cnt.2 ⟨(isUpg_take M (by omega) _).mpr ⟨c-1,by omega,hu⟩,he⟩⟩

theorem leaf (g : Chain M d j t) :
    d+t ∈ children M c ∧ entry M 2 (d+t) = 0 ∧ entry M 1 (d+t) ≤ entry M 1 c := by
  have := g.before
  have := g.size
  have lt := v.old
  obtain ⟨ht,hn⟩ := v.top_change g
  have hm : d+t ∈ children (M.take (d+t+1)) c := by
    by_contra no
    apply hn
    rw [← topped_take_eq (by rw [List.length_take];omega : d+t+1 = (M.take (d+t+1)).length)
      lt no,List.take_take,min_eq_left (by omega)]
    exact ht
  have ne : col (M.take (d+t+1)) (d+t) ≠ Ytosk.bump (M.take (d+t+1)) c := by
    have last := children_split_x (by rw [List.length_take];omega : d+t+1 = (M.take (d+t+1)).length) hm
    intro e
    apply hn
    rw [topped,List.getLast?_eq_some_iff.mpr ⟨_,last⟩]
    exact decide_eq_true e
  rw [children_take,List.mem_filter] at hm
  rw [col_take M (by omega),bump_take M (by omega)] at ne
  obtain ⟨X,J⟩ := sInvXJ_std g.std.1 g.std.2
  have le := X.loc.2.1 _ _ v.top hm.1
  refine ⟨hm.1,?_,le⟩
  by_contra h
  have hp := (mem_children_iff.mp hm.1).2
  have mid := le.antisymm (J _ _ h hp)
  have := X.z2 (d+t)
  apply ne
  rw [col_eq_entries,Ytosk.bump,X.r0p _ _ hp,mid,show entry M 2 (d+t) = 1 by omega]

theorem fence (g : Chain M d j t) :
    ∃ r, c = d+r+1 ∧ Fence M d j t s r := by
  have := (mem_children v.child).1
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c-1)
  obtain rfl : c = d+r+1 := by omega
  have hu := (v.toRaisedAt.unseen g.std v.old v.hidden).1
  exact ⟨r,rfl,g,v.toRaisedAt,by simpa using hu⟩

theorem appears_last (g : Chain M d j t) (hv : Prior M) :
    CL (M.take (d+t+1)) (d+s) = CL (M.take (d+t)) (d+s) ++ [c] := by
  have := g.before
  have := g.size
  have := v.old
  have prior {a} (ha : a ≤ d+t+1) : Prior (M.take a) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  have eq {a} (ha : c < a) (ha' : a ≤ d+t+1) :
      ∃ L, CL (M.take a) (d+s) = CL (M.take c) (d+s) ++ L ∧ ∀ b ∈ L, b = c := by
    have hc : c ∈ children (M.take a) (d+s) := by
      rw [children_take,List.mem_filter];exact ⟨v.child,decide_eq_true ha⟩
    obtain ⟨L,hL,max⟩ := cl_tail (Sibling.take g.std) (prior ha') hc
    rw [List.take_take,min_eq_left (by omega)] at hL
    refine ⟨L,hL,?_⟩
    intro b hb
    have ch := cl_mem_children (show b ∈ CL (M.take a) (d+s) by rw [hL];exact List.mem_append_right _ hb)
    rw [children_take,List.mem_filter] at ch
    have hl : b < a := of_decide_eq_true ch.2
    by_contra hn
    exact not_anc_sib v.child ch.1 (Ne.symm hn) (anc_between v.path _ (max _ hb) (by omega))
  obtain ⟨R,hR,er⟩ := eq v.old (by omega)
  have em : R = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    exact v.hidden (by rw [hR,← er _ hb];exact List.mem_append_right _ hb)
  rw [em,List.append_nil] at hR
  obtain ⟨L,hL,el⟩ := eq (by omega : c < d+t+1) le_rfl
  rw [← hR] at hL
  cases L with
  | nil => rw [List.append_nil] at hL;exact (v.hidden (hL ▸ v.appears)).elim
  | cons b L =>
    obtain rfl := el b List.mem_cons_self
    have order := cl_sorted (M.take (d+t+1)) (d+s)
    rw [hL] at order
    have nil : L = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 a ha).ne
        (el a (List.mem_cons_of_mem _ ha)).symm
    rwa [nil] at hL
end Revealed

#print axioms Revealed.leaf
#print axioms Revealed.appears_last
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
