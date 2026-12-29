import Inverse.VaultReturnOpening

/-! # A child revealed by a single column receives a bottom-zero leaf -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem unseen_child (hs : standard M) (child : c ∈ children M i)
    (high : entry M 1 c = entry M 1 i + 1)
    (hl : c < a) (hn : c ∉ CL (M.take a) i) :
    upg M (c-1) = some c ∧ topped (M.take a) c = true := by
  have hm := (mem_children child).1
  have hS := Sibling.take (i:=a) hs
  have hc : ¬ Counted (M.take a) i c := by
    intro cnt
    exact hn (List.mem_filter.mpr ⟨by rw [children_take,List.mem_filter]
                                      exact ⟨child,decide_eq_true hl⟩,decide_eq_true cnt⟩)
  have ne : col (M.take a) c ≠ Ytosk.bump (M.take a) i := by
    rw [col_take M hl,bump_take M (by omega)]
    intro e
    have := bump_e1 e
    have := high
    omega
  obtain ⟨hup,ht⟩ := (not_counted_iff hc).resolve_left ne
  have hj := (upg_prev_of_topped (sInvXJ_std hS.1 hS.2).1.toSInv.uat hup ht).2
  rw [upg_take M (by omega)] at hj
  exact ⟨hj,ht⟩


structure Opened (M : Mat) (i c u : Nat) : Prop where
  child : c ∈ children M i
  old : c < u
  high : entry M 1 c = entry M 1 i + 1
  bot : entry M 2 c = 1
  hidden : c ∉ CL (M.take u) i
  counted : c ∈ CL (M.take (u+1)) i

namespace Opened
variable (f : Opened M i c u)
include f

theorem change (hs : standard M) (hl : u < M.length) :
    topped (M.take u) c = true ∧ topped (M.take (u+1)) c ≠ true := by
  obtain ⟨hu,ht⟩ := unseen_child hs f.child f.high f.old f.hidden
  have cnt : Counted (M.take (u+1)) i c := of_decide_eq_true (List.mem_filter.mp f.counted).2
  have := (mem_children f.child).1
  have := f.old
  exact ⟨ht,fun he => cnt.2 ⟨(isUpg_take M (by omega) _).mpr ⟨c-1,by omega,hu⟩,he⟩⟩

theorem leaf (hs : standard M) (hl : u < M.length) :
    u ∈ children M c ∧ entry M 2 u = 0 ∧ entry M 1 u ≤ entry M 1 c := by
  have lt := f.old
  have bot := f.bot
  obtain ⟨ht,hn⟩ := f.change hs hl
  have hm : u ∈ children (M.take (u+1)) c := by
    by_contra no
    apply hn
    rw [← topped_take_eq (by rw [List.length_take];omega : u+1 = (M.take (u+1)).length)
      lt no,List.take_take,min_eq_left (by omega)]
    exact ht
  have ne : col (M.take (u+1)) (u) ≠ Ytosk.bump (M.take (u+1)) c := by
    have last := children_split_x (by rw [List.length_take];omega : u+1 = (M.take (u+1)).length) hm
    intro e
    apply hn
    rw [topped,List.getLast?_eq_some_iff.mpr ⟨_,last⟩]
    exact decide_eq_true e
  rw [children_take,List.mem_filter] at hm
  rw [col_take M (by omega),bump_take M (by omega)] at ne
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have le := X.loc.2.1 _ _ bot hm.1
  refine ⟨hm.1,?_,le⟩
  by_contra h
  have hp := (mem_children_iff.mp hm.1).2
  have mid := le.antisymm (J _ _ h hp)
  have := X.z2 (u)
  apply ne
  rw [col_eq_entries,Ytosk.bump,X.r0p _ _ hp,mid,show entry M 2 (u) = 1 by omega]


end Opened

#print axioms Opened.leaf
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
