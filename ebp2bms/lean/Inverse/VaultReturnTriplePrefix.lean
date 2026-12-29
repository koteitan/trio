import Inverse.VaultReturnVisitFloor

/-! # All preceding children before a high triple have the same three-column shape -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Triple.previous (hs : standard M) (f : Triple M (x+m))
    (ch : x+m ∈ children M x) (hi : entry M 1 x < entry M 1 (x+m))
    (top : entry M 2 (x+m) = 1) (ne : m ≠ 1) :
    ∃ l, l+3 = m ∧ x+l ∈ children M x ∧ Triple M (x+l) := by
  have := (mem_children ch).1
  obtain ⟨d,A,B,he⟩ := pred_split (children_sorted M x) (first_child ch) ch (by omega)
  obtain ⟨lt,hd,_,no⟩ := split_consec (children_sorted M x) he
  have X := (sInvXJ_std hs.1 hs.2).1
  have nn : Neighbors M x d (x+m) :=
    ⟨hd,ch,lt,fun e hm l => le_of_not_gt fun e' => no e hm ⟨l,e'⟩,
      t_child_col X (mem_children_iff.mp ch).2 (mem_children ch).2 top hi hd lt.le,hi,top⟩
  have tr := triple_of_high hs (high_left hs nn
    ⟨_,_,f.bumpChild,f.shape,f.grand,f.mid.ge⟩)
  have lower : d+2 < x+m := by
    by_contra! le
    exact not_anc_sib hd ch lt.ne
      (anc_between ((anc0_of_child tr.bumpChild).trans (anc0_of_child tr.grand)) (x+m) lt.le le)
  have := (mem_children hd).1
  have next := tr.next hs hd (anc_between (anc0_of_child ch) (d+3) (by omega) lower)
    (by have := (mem_children ch).2;omega)
  have bound : x+m ≤ d+3 := nn.next _ next (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ d)
  exact ⟨l,by omega,hd,tr⟩

theorem Fit.forward_child (hs : standard M) (g : Fit M x i r t) (l : m < t)
    (ch : x+m ∈ children M x) : i+m ∈ children M i := by
  have := g.size
  have := g.depth
  have := (mem_children ch).1
  have path := (g.same.ancestor l.le (Nat.zero_le _) (g.same.depth l)).mp (anc0_of_child ch)
  simp only [Nat.add_zero] at path
  obtain ⟨d,hd,ha⟩ := child_toward path (by omega) (by omega)
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp hd).2
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := g.same.depth l
  obtain rfl : d = i+m := by
    by_contra ne
    have := anc0_e0_lt ha ne
    omega
  exact hd

theorem Fit.forward_triple (hs : standard M) (g : Fit M x i r t) (l : m+2 < t)
    (ch : x+m ∈ children M x) (hi : entry M 1 x < entry M 1 (x+m))
    (f : Triple M (x+m)) : Triple M (i+m) := by
  have := g.size
  have X := (sInvXJ_std hs.1 hs.2).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 hi
  have := (mem_children ch).1
  have := f.size
  have shift (s) (le : s ≤ m+2) (pr : par M 1 (x+s) = some x) :
      entry M 1 (i+s) = entry M 1 (x+s)+r := by
    rw [g.same.middle (by omega),if_pos (le1_par1_up (le1_self (by omega)) pr (by omega))]
  have e := shift m (by omega) hp
  have e' := shift (m+1) (by omega) (t_bump_par1 f.bumpChild f.shape hp)
  have e'' := shift (m+2) le_rfl (f.parent ch hi)
  have d := g.same.depth (by omega : m < t)
  have d' := g.same.depth (by omega : m+1 < t)
  have d'' := g.same.depth l
  have bot := e2_of_col (g.same (m+1) (by omega))
  change entry M 2 (i+m+1) = entry M 2 (x+m+1) at bot
  have := X.r0p _ _ (mem_children_iff.mp f.bumpChild).2
  have := X.r0p _ _ (mem_children_iff.mp f.grand).2
  have one : entry M 2 (x+m+1) = 1 := e2_of_col f.shape
  have := bump_e1 f.shape
  have := f.mid
  simp only [← Nat.add_assoc] at e' e'' d' d''
  constructor
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  · rw [col_eq_entries,bump];simp only [Prod.mk.injEq];omega
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by
      change entry M 0 (i+m+1) < entry M 0 (i+m+2);omega)⟩
  · omega


#print axioms Triple.previous
#print axioms Fit.forward_triple
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
