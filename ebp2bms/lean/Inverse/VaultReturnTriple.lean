import Inverse.VaultReturnOldTerm

/-! # The three columns forced by a high bump grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Triple (M : Mat) (c : Nat) : Prop where
  bumpChild : c+1 ∈ children M c
  shape : col M (c+1) = bump M c
  grand : c+2 ∈ children M (c+1)
  mid : entry M 1 (c+2) = entry M 1 c

theorem triple_of_high (hs : standard M) (hh : High M c) : Triple M c := by
  obtain ⟨j,k,hj,hjb,hk,hle⟩ := hh
  have X := (sInvXJ_std hs.1 hs.2).1
  have hR0 := X.r0p
  have hZ1 := X.loc.2.1
  have hZ2 := X.z2
  have only := AC2.bumpOnly_std hs.1 hs.2 c j k hj hjb hk hle
  have hc1ch := first_child hj
  have heq : c+1 = j := by simpa [only] using hc1ch
  subst j
  have hchild := first_child hk
  have hc1 := (mem_children_iff.mp hc1ch).2
  have hj1 := (mem_children_iff.mp hchild).2
  have he1j := bump_e1 hjb
  have he2j : entry M 2 (c+1) = 1 := e2_of_col hjb
  have he1k : entry M 1 c ≤ entry M 1 (c+1+1) := by
    have h := AQS.sib_colLe X.loc.1 hchild hk (mem_children hk).1
    have hu := hR0 _ _ hj1
    have hv := hR0 _ _ (mem_children_iff.mp hk).2
    unfold colLe at h
    rw [entry_col M k,entry_col M (c+1+1)] at h
    simp only at h
    omega
  exact ⟨hc1ch,hjb,hchild,le_antisymm
    ((hZ1 _ _ he2j hchild).trans_eq he1j) he1k⟩

namespace Triple
variable (f : Triple M c)
include f

theorem size : c+2 < M.length := (mem_children f.grand).2

theorem leaf (hs : standard M) : entry M 2 (c+2) = 0 ∧ children M (c+2) = [] := by
  have h := (sInvXJ_std hs.1 hs.2).1.loc.2.2.2 _ _ _ f.bumpChild f.shape f.grand f.mid.ge
  exact ⟨h.1,h.2.1⟩

theorem only (hs : standard M) :
    children M c = [c+1] ∧ children M (c+1) = [c+2] := by
  have last := ((sInvXJ_std hs.1 hs.2).1.loc.2.2.2 _ _ _ f.bumpChild f.shape f.grand f.mid.ge).2.2.1
  refine ⟨AC2.bumpOnly_std hs.1 hs.2 _ _ _ f.bumpChild f.shape f.grand f.mid.ge,?_⟩
  obtain ⟨A,e⟩ := List.getLast?_eq_some_iff.mp last
  have sorted := children_sorted M (c+1)
  rw [e] at sorted ⊢
  have nil : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have := (List.pairwise_append.mp sorted).2.2 _ ha (c+2) (by simp)
    have := (mem_children (show a ∈ children M (c+1) by rw [e];simp [ha])).1
    omega
  rw [nil];rfl

theorem parent (ch : c ∈ children M i) (high : entry M 1 i < entry M 1 c) :
    par M 1 (c+2) = some i :=
  par1_same_of_eq f.size (mem_children_iff.mp f.grand).2 (f.mid.trans (bump_e1 f.shape).symm)
    (t_bump_par1 f.bumpChild f.shape (par1_of_child (mem_children_iff.mp ch).2 high))

omit f in
theorem lift (f : Triple (M.take b) c) : Triple M c := by
  have h := f.size
  rw [List.length_take] at h
  have e := f.shape
  have m := f.mid
  rw [col_take M (by omega),bump_take M (by omega)] at e
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at m
  exact ⟨(List.mem_filter.mp (children_take M _ _ ▸ f.bumpChild)).1,e,
    (List.mem_filter.mp (children_take M _ _ ▸ f.grand)).1,m⟩

theorem next (hs : standard M) (hc : c ∈ children M i) (path : Anc0 M i (c+3))
    (hl : c+3 < M.length) : c+3 ∈ children M i := by
  have := (mem_children hc).1
  obtain ⟨m,hm,ha⟩ := child_toward path (by omega) hl
  have : c ≤ m := by
    by_contra! lt
    exact not_anc_sib hm hc lt.ne (anc_between ha c lt.le (by omega))
  have eq : m ≠ c := by
    rintro rfl
    have h1 := anc0_last_child (show (children M m).getLast? = some (m+1) by rw [(f.only hs).1];rfl)
      ha (by omega) hl
    have h2 := anc0_last_child (show (children M (m+1)).getLast? = some (m+2) by rw [(f.only hs).2];rfl)
      h1 (by omega) hl
    have := anc0_leaf (f.leaf hs).2 h2
    omega
  have ne : m ≠ c+1 := fun e => not_anc_sib hc hm (by omega) (e.symm ▸ anc0_of_child f.bumpChild)
  have ne' : m ≠ c+2 := fun e => not_anc_sib hc hm (by omega)
    (e.symm ▸ (anc0_of_child f.bumpChild).trans (anc0_of_child f.grand))
  have := ha.le
  rwa [show c+3 = m by omega]

theorem jump (hs : standard M) (hc : c ∈ children M i) (hi : entry M 2 i = 0)
    (high : entry M 1 i < entry M 1 c) (ch : c+3 ∈ children M i)
    (mid : entry M 1 (c+3) = entry M 1 c) (top : entry M 2 (c+3) = 1) :
    upg M (c+2) = some (c+3) := by
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have he : col M (c+3) = (entry M 0 i+1,entry M 1 (c+2),entry M 2 i+1) := by
    rw [col_eq_entries,(sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp ch).2,mid,top,hi,f.mid]
  have := (mem_children ch).2
  have := f.mid
  have := (f.leaf hs).1
  unfold upg
  rw [if_neg (by omega),f.parent hc high]
  change (if par M 1 (c+3) = some i ∧ col M (c+3) = _ then some (c+3) else _) = _
  rw [if_pos ⟨hp,he⟩]

end Triple


#print axioms triple_of_high
#print axioms Triple.only
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
