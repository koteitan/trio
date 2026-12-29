import Inverse.VaultReturnLowGuard

/-! # The first grandchild either matches or is the leaf of a left triple -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem LowIndex.leading (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk (a+m)) (tr : GuardTransfer M x a)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length)
    (f : LowIndex M rk x b a u m) (fr : Front M (x+m))
    (left : Pieces (RowsAt (M.take b) (x+m))) (right : Pieces (RowsAt M (a+m)))
    (le : weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (a+m))) :
    ∃ c k, Under M (a+m) c ∧ k ∈ children M c ∧
      (valuation (M.take b)).o (x+m+2) ≤ (valuation M).o k ∧
      entry M 1 (x+m+2) ≤ entry M 1 k := by
  have := f.deep
  have hf : Front (M.take b) (x+m) := by
    refine ⟨?_,?_,?_⟩
    · rw [children_take,List.mem_filter];exact ⟨fr.first,decide_eq_true (by omega)⟩
    · rw [col_take M (by omega),bump_take M (by omega),fr.bumpCol]
    rw [children_take,List.mem_filter];exact ⟨fr.grand,decide_eq_true (by omega)⟩
  have gt : ∃ c ∈ children M (a+m), col M c = bump M (a+m) ∧ ∃ k ∈ children M c,
      (valuation (M.take b)).o (x+m+2) ≤ (valuation M).o k := by
    by_contra! hgt
    apply le.not_gt
    apply weight_strict left right
    obtain ⟨L,R,eq⟩ := hf.blocks_cons (valuation (M.take b))
    refine ⟨[],_,_,_,eq,rfl,?_⟩
    intro l hl
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hc
    refine ⟨[],_,_,_,rfl,rfl,?_⟩
    intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    exact hgt c hm (of_decide_eq_true hb) k hk
  obtain ⟨c,hc,eq,k,hk,ge⟩ := gt
  have low : entry M 1 k < entry M 1 (a+m) :=
    lt_of_not_ge fun le => f.low ⟨_,_,hc,eq,hk,le⟩
  refine ⟨c,k,⟨hc,eq⟩,hk,ge,le_of_not_gt (fun lt => ge.not_gt ?_)⟩
  exact tr.lower H hv h hh v f.left f.right (br.high _ f.left (by omega)).1
    (target.high _ f.right (by omega)).1 f.bumpLeft ⟨hc,eq⟩ fr.grand hk (by omega) bl lt low

structure LowFront (M : Mat) (x b a u m : Nat) : Prop where
  left : Front M (x+m)
  right : Front M (a+m)
  le : entry M 1 (x+m+2) ≤ entry M 1 (a+m+2)
  alt : (m+2 < u ∧ entry M 1 (x+m+2) = entry M 1 (a+m+2) ∧
      (valuation (M.take b)).o (x+m+2) ≤ (valuation M).o (a+m+2)) ∨
    (m+2 = u ∧ Triple M (x+m) ∧ entry M 1 x < entry M 1 (a+u))

theorem LowIndex.pair (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk (a+m)) (tr : GuardTransfer M x a)
    (br : HighBranch M x (b-1)) (target : HighBranch M a (a+u-1))
    (gap : HeartGap M x a r u) (len : x+u < b) (bl : b < M.length)
    (f : LowIndex M rk x b a u m) (fr : Front M (x+m))
    (left : Pieces (RowsAt (M.take b) (x+m))) (right : Pieces (RowsAt M (a+m)))
    (le : weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (a+m))) :
    LowFront M x b a u m := by
  obtain ⟨c,k,hc,hk,ge,mid⟩ := f.leading H hv h hh v tr br target len bl fr left right le
  obtain ⟨full,le'⟩ := front_of H.std hc.1 hc.2 hk
  have := f.deep
  have lo : entry M 1 (a+m+2) < entry M 1 (a+m) :=
    lt_of_not_ge fun h' => f.low ⟨_,_,full.first,full.bumpCol,full.grand,h'⟩
  have := (br.high _ f.left (by omega)).1
  have := (target.high _ f.right (by omega)).1
  have root := gap.same.middle gap.pos
  simp only [Nat.add_zero,if_pos (le1_self (by omega : x < M.length))] at root
  refine ⟨fr,full,mid.trans le',?_⟩
  rcases lt_or_eq_of_le (by omega : m+2 ≤ u) with l|e
  · have eq := gap.same.middle l
    simp only [← Nat.add_assoc] at eq
    have same : entry M 1 (x+m+2) = entry M 1 (a+m+2) := by
      split at eq
      · rename_i gd
        rw [← Nat.add_assoc] at gd
        have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
        omega
      omega
    exact .inl ⟨l,same,ge.trans (grand_le_first H hv h hh v.lower v.small v.positive v.bottom
      hc.1 hc.2 hk (by omega))⟩
  subst u
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have dep := gap.same.depth f.inside
  have := X.r0p _ _ (mem_children_iff.mp fr.grand).2
  have := X.r0p _ _ (mem_children_iff.mp full.grand).2
  have := e0_of_col fr.bumpCol
  have := e0_of_col full.bumpCol
  have := grand_zero H.std fr.first fr.bumpCol fr.grand
  have := X.loc.2.1 _ _ (e2_of_col fr.bumpCol) fr.grand
  have := bump_e1 fr.bumpCol
  have hd := gap.drop
  rw [entry_col M (a+(m+2))] at hd
  simp only [heartCol,TRIO.collt,← Nat.add_assoc] at hd
  split at hd
  · rename_i gd
    rw [← Nat.add_assoc] at gd
    have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
    exact .inr ⟨rfl,⟨fr.first,fr.bumpCol,fr.grand,by omega⟩,by rw [← Nat.add_assoc];omega⟩
  omega


#print axioms LowIndex.leading
#print axioms LowIndex.pair
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
