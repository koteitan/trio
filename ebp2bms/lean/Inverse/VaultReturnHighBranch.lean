import Inverse.VaultReturnFirstHigh

/-! # Direct children before a shifted difference have the maximal column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure HighBranch (M : Mat) (i b : Nat) : Prop where
  path : Anc0 M i b
  high : ∀ k ∈ children M i, k ≤ b →
    entry M 1 k = entry M 1 i+1 ∧ entry M 2 k = 1

theorem RaisedAt.branch (hs : standard M) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) : HighBranch M (d+s) (d+t) := by
  refine ⟨(anc0_of_child rise.child).trans rise.path,?_⟩
  intro k hk hl
  have le : k ≤ c := by
    by_contra! gt
    exact not_anc_sib rise.child hk gt.ne (anc_between rise.path k gt.le hl)
  have X := (sInvXJ_std hs.1 hs.2).1
  have hp := (mem_children_iff.mp hk).2
  have := X.r0p _ _ hp
  have := X.r0p _ _ (mem_children_iff.mp rise.child).2
  have := X.r1s _ _ hp
  have := X.z2 k
  have := rise.rise
  have col := AQS.sib_colLe X.loc.1 hk rise.child le
  rw [entry_col M k,entry_col M c] at col
  simp only [colLe] at col
  omega

theorem HighBranch.copy (hs : standard M) (f : HighBranch M x b)
    (v : Fit M x i r t) (end' : x+t ≤ b) :
    HighBranch M i (i+t-1) := by
  have := v.before
  have := v.size
  have := v.pos
  have := v.depth
  have X := (sInvXJ_std hs.1 hs.2).1
  constructor
  · have e := v.same.ancestor (by omega : t-1 ≤ t) (Nat.zero_le _) (v.same.depth (by omega))
    simp only [Nat.add_zero] at e
    rw [show i+t-1 = i+(t-1) by omega]
    exact e.mp (anc_between f.path _ (by omega) (by omega))
  intro k hk hl
  have := (mem_children hk).1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le this.le
  have hu : u < t := by omega
  have path := anc_between f.path (x+u) (by omega) (by omega)
  obtain ⟨m,hm,anc⟩ := child_toward path (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hm).2
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  have := v.same.depth hu
  obtain rfl : m = x+u := by
    by_contra h
    have := anc0_e0_lt anc h
    omega
  obtain ⟨high,top⟩ := f.high _ hm (by omega)
  have guard := le1_par1_up (le1_self (by omega : x < M.length))
    (par1_of_child (mem_children_iff.mp hm).2 (by omega)) (by omega : x+u < M.length)
  have first := v.same.middle v.pos
  have mid := v.same.middle hu
  have bot := e2_of_col (v.same u hu)
  change entry M 2 (i+u) = entry M 2 (x+u) at bot
  simp only [Nat.add_zero,if_pos guard,if_pos (le1_self (by omega : x < M.length))] at first mid
  omega

theorem HighBranch.first (hs : standard M) (f : HighBranch M i b) (hi : i < b)
    (hl : b < M.length) : FirstHigh M i := by
  obtain ⟨k,hk,ha⟩ := child_toward f.path hi.ne hl
  obtain ⟨mid,top⟩ := f.high _ hk ha.le
  exact first_high_of_child hs hk (by omega) top


#print axioms HighBranch.copy
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
