import Inverse.VaultReturnLowFrame

/-! # New grandchildren after the cut have strictly smaller labels -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt
namespace LowFrame
variable (f : LowFrame M p n rk x b a r u m)
include f

theorem pull (hl : x ≤ c) (hc : c < x+u) (path : Anc0 M (c+(a-x)) (a+u)) :
    Anc0 M c (x+u) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show x+l+(a-x) = a+l by have := f.before;omega] at path
  exact high_ancestor f.gap (by omega) path

theorem tail (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (leaf : x+u ∈ children M c)
    (hk : k ∈ children M (c+(a-x))) (late : a+u ≤ k) :
    (valuation M).o k < (valuation (M.take b)).o (x+u) := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := f.before
  have := f.len
  have := f.inside
  have hl := f.gap.size
  have cl := (mem_children hc).2
  have cm := (mem_children hc).1
  rw [List.length_take] at cl
  obtain ⟨lb,rb⟩ := f.under H.std hv hc
  have hr := anc_between (anc0_of_child hk) (a+u) (by omega) late
  have mid := (front_of H.std lb.1 lb.2 leaf).2.trans f.ceiling
  have ng : ¬ TRIO.le1 M x (x+u) := by
    intro gd
    exact mid.not_gt ((le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega))
  have drop := f.gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [heartCol,TRIO.collt,if_neg ng] at drop
  have := grand_zero H.std lb.1 lb.2 leaf
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := e0_of_col rb.2
  have := e0_of_col lb.2
  have := f.gap.same.depth f.inside
  obtain ⟨j,hj,ha⟩ := child_toward hr (by omega) hl
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  obtain rfl : j = a+u := by
    by_contra hn
    have := anc0_e0_lt ha hn
    omega
  have lt := (child_mid H.std hj hk late).trans_lt (by omega : entry M 1 (a+u) < entry M 1 (x+u))
  exact f.guard.lower H hv h hh f.rank f.left f.right (f.source.high _ f.left (by omega)).1
    (f.target.high _ f.right (by omega)).1 lb rb leaf hk f.len f.size lt
    (lt_of_not_ge fun le => f.low ⟨_,_,rb.1,rb.2,hk,le⟩)

theorem active (hs : standard M) (new : New M (a+m) (a+u)) :
    ∃ c ∈ children (M.take (x+u)) (x+m), Anc0 M c (x+u) := by
  obtain ⟨path,deep⟩ := f.new_depth hs f.gap f.source f.len f.size new
  have := f.len
  have := f.size
  have := f.inside
  obtain ⟨c,hc,ha⟩ := child_toward path (by omega) (by omega)
  have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp hc).2
  have lt := ha.le.lt_of_ne (by intro e;subst c;omega)
  exact ⟨c,by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true lt⟩,ha⟩

end LowFrame


#print axioms LowFrame.tail
#print axioms LowFrame.active
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
