import Inverse.VaultReturnLowMatched

/-! # Every matched bump row is copied without changing its grandchildren -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt

structure LowFrame (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m : Nat) : Prop
    extends MatchedIndex M rk x b a u m where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  source : HighBranch M x (b-1)
  target : HighBranch M a (a+u-1)
  guard : GuardTransfer M x a
  rank : BumpAt M p n rk (a+m)
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  base : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a)

namespace LowFrame
variable (f : LowFrame M p n rk x b a r u m)
include f

theorem common (hs : standard M) (hv : Prior M) :
    bumps (M.take (x+u)) (x+m) = children (M.take (x+u)) (x+m) ∧
    bumps (M.take (a+u)) (a+m) = (children (M.take (x+u)) (x+m)).map (· + (a-x)) := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have := (mem_children f.left).1
  have al := f.gap.size
  have hl : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have e := f.link.cl _ (by omega) hl
  have k := f.link.kids _ (by omega) hl
  rw [show x+m+(a-x) = a+m by omega] at e k
  have right : CL (M.take (a+u)) (a+m) = [] := by
    by_contra ne
    exact f.inc.ne (index_fixed hs hv al.le ne).symm
  have left : CL (M.take (x+u)) (x+m) = [] := by simpa [e] using right
  have lz := (f.source.high _ f.left (by omega)).2
  have rz := f.rank.bottom
  have lt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),lz]) left
  have rt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),rz]) right
  constructor
  · exact List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h lt))
  exact (List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h rt))).trans k

theorem under (hs : standard M) (hv : Prior M) (hc : c ∈ children (M.take (x+u)) (x+m)) :
    Under M (x+m) c ∧ Under M (a+m) (c+(a-x)) := by
  have := f.inside
  have := f.before
  obtain ⟨l,r⟩ := f.common hs hv
  have left := mem_bumps.mp (show c ∈ bumps (M.take (x+u)) (x+m) by rwa [l])
  have right := mem_bumps.mp (show c+(a-x) ∈ bumps (M.take (a+u)) (a+m) by rw [r];exact List.mem_map_of_mem hc)
  obtain ⟨_,hl⟩ := left
  obtain ⟨hm,hr⟩ := right
  rw [children_take,List.mem_filter] at hc hm
  have := of_decide_eq_true hc.2
  rw [col_take _ (by omega),bump_take _ (by omega)] at hl hr
  exact ⟨⟨hc.1,hl⟩,⟨hm.1,hr⟩⟩

theorem row (hc : c ∈ children (M.take (x+u)) (x+m)) :
    children (M.take (a+u)) (c+(a-x)) = (children (M.take (x+u)) c).map (· + (a-x)) :=
  f.link.kids _ (by have := (mem_children hc).1;omega) (mem_children hc).2

theorem unshifted (hs : standard M) (hv : Prior M)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (hk : k ∈ children (M.take (x+u)) c) :
    (valuation (M.take (a+u))).o (k+(a-x)) = (valuation (M.take (x+u))).o k ∧
    (valuation (M.take (a+u))).v (k+(a-x)) = (valuation (M.take (x+u))).v k := by
  have hb := (f.under hs hv hc).1
  have := (mem_children hc).1
  have := (mem_children hk).1
  have kl := (mem_children hk).2
  apply f.link.low k (by omega) kl
  intro gd
  have hlt := (le1_window kl (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
  rw [List.length_take] at kl
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at hlt
  rw [children_take,List.mem_filter] at hk
  exact hlt.not_ge ((front_of hs hb.1 hb.2 hk.1).2.trans f.ceiling)
end LowFrame


#print axioms LowFrame.common
#print axioms LowFrame.unshifted
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
