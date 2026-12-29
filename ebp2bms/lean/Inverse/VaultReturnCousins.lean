import Inverse.VaultReturnStrict

/-! # Comparing grandchildren across different bump children

A failure can be chosen of least call rank across all windows.
Below that rank, an output can be compared with a sibling's output
or with the corresponding offset in an earlier sibling's subtree.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem siblings_split (hs : standard M) (hv : Prior M)
    (hd : d ∈ children M i) (hj : j ∈ children M i)
    (g : Gap M d j t) (ht : 0 < t) : Chain M d j t := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hz : entry M 0 d = entry M 0 j := by
    rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2]
  apply Chain.base hs
  refine ⟨g.before,by omega,g.size,?_,?_,synced hs hv hd hj g,.inl ⟨i,hd,hj,g⟩⟩
  · intro a ha
    have he := g.same a ha
    rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
    exact ⟨by omega,he.2⟩
  have hh := g.drop
  rw [colLtB,decide_eq_true_eq,entry_col M (d+t)] at hh
  simpa only [translateCol,hz,Nat.sub_self,Nat.add_zero,TRIO.collt] using hh

theorem sibling_offset (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ih : BelowRank M rk r) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hle : d ≤ j) (same : EqBlock M d j (s+1)) (hl : j+s < M.length)
    (hr : rk true (j+s) < r) (hr' : rk true (d+s) < rk true n) :
    (valuation M).o (j+s) ≤ (valuation M).o (d+s) := by
  rcases lt_or_eq_of_le hle with hlt|rfl
  case inr => exact le_rfl
  have := H.len
  apply le_trans _ ((grow H h hh (by omega : d+s < p)).1 hr')
  by_cases he : EqBlock M d j (M.length-j)
  · have eq := insert_eq H.std hv (by omega) (overlap_insert hd hj hlt he)
      (by omega : d ≤ d+s) (by omega)
    rw [show d+s+(j-d) = j+s by omega] at eq
    rw [← eq.1]
    exact prior_le H.std hv (by omega) (by omega) (by omega)
  obtain ⟨t,g⟩ := gap H.std hd hj hlt he
  have := g.lower same
  have := g.size
  have gt := siblings_split H.std hv hd hj g (by omega)
  have ho : (valuation M).o (j+s) ≤ (valuation (M.take (d+t+1))).o (d+s) :=
    ih gt true s (by omega) hr
  exact ho.trans (prior_le H.std hv (by omega) (by omega) (by omega))

theorem grand_zero (hs : standard M) (hc : c ∈ children M y)
    (ec : col M c = bump M y) (hk : k ∈ children M c) : entry M 2 k = 0 := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  by_contra hn
  have := J _ _ hn (mem_children_iff.mp hk).2
  have := bump_e1 ec
  exact hn (X.loc.2.2.2 _ _ _ hc ec hk (by omega)).1

theorem grand_le_first (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ih : BelowRank M rk (rk false y)) (hr : rk false y < rk true n)
    (hy : entry M 1 y ≠ 0) (hy' : entry M 2 y = 1)
    (hc : c ∈ children M y) (ec : col M c = bump M y) (hk : k ∈ children M c)
    (he : entry M 1 k = entry M 1 (y+2)) :
    (valuation M).o k ≤ (valuation M).o (y+2) := by
  have hs := H.std
  have X := (sInvXJ_std hs.1 hs.2).1
  have fr := (front_of hs hc ec hk).1
  have h₁ := first_child hk
  have hh' := (front_of hs hc ec h₁).2
  have hkc := (mem_children hk).1
  have := child_mid hs h₁ hk hkc
  have hmid : entry M 1 (c+1) = entry M 1 (y+2) := by omega
  have rank := ((h.rank _ ((mem_children hc).1.trans (mem_children hc).2)).2.2 hy).2.2
    (by omega : entry M 2 y ≠ 0)
  have first := rank _ hc ec _ h₁
  have last := rank _ fr.first fr.bumpCol _ fr.grand
  have eq : col M (c+1) = col M k := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ (mem_children_iff.mp h₁).2,
      X.r0p _ _ (mem_children_iff.mp hk).2,hmid,he,grand_zero hs hc ec h₁,grand_zero hs hc ec hk]
  have le := sibling_offset H hv h hh ih h₁ hk hkc (s:=0) (by
    intro a ha
    obtain rfl : a = 0 := by omega
    exact eq) (mem_children hk).2 (rank _ hc ec _ hk) (first.trans hr)
  have eq' : EqBlock M (y+1) c (1+1) := by
    intro a ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · exact fr.bumpCol.trans ec.symm
    change col M (y+2) = col M (c+1)
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ (mem_children_iff.mp fr.grand).2,
      X.r0p _ _ (mem_children_iff.mp h₁).2,hmid,grand_bottom hs fr,grand_zero hs hc ec h₁]
    rw [X.r0p _ _ (mem_children_iff.mp fr.first).2,X.r0p _ _ (mem_children_iff.mp hc).2]
  exact le.trans (sibling_offset H hv h hh ih (s:=1) (d:=y+1) (j:=c) fr.first hc (mem_children hc).1 eq'
    (mem_children h₁).2 first (last.trans hr))

theorem first_tie (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (bad : DeepWeight M d j t s) :
    (valuation M).o (j+s+2) = (valuation (M.take (d+t+1))).o (d+s+2) ∧
    ¬ Quiet M (d+t) (d+s+2) := by
  obtain ⟨c,hc,ec,k,hk,eq,ge⟩ := bad.witness
  have le := ge.trans (grand_le_first H hv h hh ctx.lower ctx.small bad.positive bad.bottom hc ec hk eq)
  have hl := ctx.window.size
  have ht := ctx.within
  have rank := ((h.rank _ (by omega : j+s < M.length)).2.2 bad.positive).2.2
    (by have := bad.bottom;omega) _ bad.right.first bad.right.bumpCol _ bad.right.grand
  rw [Nat.add_assoc,Nat.add_assoc] at le
  rw [Nat.add_assoc] at rank
  have desc := ctx.desc bad.late rank
  rw [Nat.add_assoc,Nat.add_assoc]
  exact ⟨le_antisymm (ctx.inside true _ bad.late rank) le,
    fun path => le.not_gt (quiet_strict H hv h hh desc path)⟩

#print axioms first_tie
#print axioms grand_le_first
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
