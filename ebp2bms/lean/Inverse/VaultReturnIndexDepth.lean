import Inverse.VaultReturnIndexAdvance

/-! # A changing index has matched bump children at both ends -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure LowIndex (M : Mat) (rk : Bool → Nat → Nat) (x b a u m : Nat) : Prop
    extends IndexSlot M rk x b a u m where
  deep : m+1 < u
  bumpLeft : x+m+1 ∈ children M (x+m) ∧ col M (x+m+1) = bump M (x+m)
  bumpRight : a+m+1 ∈ children M (a+m) ∧ col M (a+m+1) = bump M (a+m)
  low : ¬ High M (a+m)

theorem IndexSlot.shape {V U : T} (hs : standard M) (hv : Prior M)
    (gap : HeartGap M x a r u) (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (step : BranchStep M x a u V U)
    (f : IndexSlot M rk x b a u m) :
    LowIndex M rk x b a u m ∨ (Triple M (a+m) ∧ m+2 < u) := by
  have := f.inside
  have al := gap.size
  have := (mem_children f.left).1
  obtain ⟨hm,hz⟩ := target.high _ f.right (by omega)
  obtain ⟨lh,lz⟩ := br.high _ f.left (by omega)
  have hp := par1_of_child (mem_children_iff.mp f.left).2 (by omega)
  have gd := le1_par1_up (le1_self (by omega)) hp (mem_children f.left).2
  obtain ⟨right,eq⟩ := bump_of_index_change hs hv f.right (by omega) hz (by omega) al f.inc.ne
  have X := (sInvXJ_std hs.1 hs.2).1
  have deeper : m+1 < u := by
    by_contra! le
    obtain rfl : u = m+1 := by omega
    have one : entry M 2 (a+m+1) = 1 := e2_of_col eq
    have := (gap.next_drop hs (by omega) gd lz right (bump_e1 eq)).2
    have := X.z2 (x+m+1)
    omega
  obtain ⟨_,q,ex,map⟩ := step
  have nil : CL (M.take (x+u)) (x+m) = [] := by
    have e := map.cl (x+m) (by omega) (by rw [List.length_take];omega)
    rw [show x+m+q = a+m by omega] at e
    by_contra ne
    exact f.inc.ne (index_fixed hs hv al.le (by rw [e];simpa using ne)).symm
  have top := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),lz]) nil
  have left : x+m+1 ∈ children M (x+m) := by
    have := gap.same.depth f.inside
    have e := gap.same.depth deeper
    simp only [← Nat.add_assoc] at e
    have := X.r0p _ _ (mem_children_iff.mp right).2
    exact mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  have shape := bump_of_topped (Sibling.take hs)
    (by rw [children_take,List.mem_filter];exact ⟨left,decide_eq_true (by omega)⟩ :
      x+m+1 ∈ children (M.take (x+u)) (x+m)) top
  rw [col_take M (by omega),bump_take M (by omega)] at shape
  by_cases high : High M (a+m)
  · have tr := triple_of_high hs high
    refine .inr ⟨tr,?_⟩
    by_contra! le
    obtain rfl : u = m+2 := by omega
    have guard := le1_par1_up (le1_self (by omega)) (t_bump_par1 left shape hp) (mem_children left).2
    obtain ⟨child,drop⟩ := HeartGap.next_drop (m:=m+1) hs gap (by omega) guard (e2_of_col shape)
      tr.grand (tr.mid.trans (bump_e1 eq).symm)
    rw [grand_zero hs left shape child] at drop
    exact Nat.not_lt_zero _ drop
  exact .inl ⟨f,deeper,⟨left,shape⟩,⟨right,eq⟩,high⟩


theorem IndexSlot.descend {V U : T} (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (len : x+u < b) (bl : b < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (step : BranchStep M x a u V U) (f : IndexSlot M rk x b a u m) :
    ∃ j, m ≤ j ∧ LowIndex M rk x b a u j := by
  suffices ∀ z m, u ≤ m+z → IndexSlot M rk x b a u m →
      ∃ j, m ≤ j ∧ LowIndex M rk x b a u j from this u m (by omega) f
  intro z
  induction z with
  | zero =>
    intro m le run
    have := run.inside
    omega
  | succ z ih =>
    intro m le run
    rcases run.shape hs hv gap br target len bl step with done|⟨tr,l⟩
    · exact ⟨_,le_rfl,done⟩
    have next := run.advance hs hv h hh hr fit gap br target zero bot len bl ab tr l
    obtain ⟨j,hj,low⟩ := ih (m+3) (by omega) next
    exact ⟨j,by omega,low⟩

#print axioms IndexSlot.shape
#print axioms IndexSlot.descend
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
