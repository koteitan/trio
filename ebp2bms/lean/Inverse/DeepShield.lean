import Inverse.LocateSecond

/-! # A stack of enclosing markers with arbitrary finite indices -/
namespace Ytosk.Inverse.Deep
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c : T} {ρ : Valn}
variable {D : Set Nat}

def Outside (N : Mat) (D : Set Nat) (j : Nat) :=
  entry N 2 j = 0 ∨ ∃ u ∈ D, entry N 0 u = entry N 0 j ∧ entry N 1 u = entry N 1 j

structure Place (N : Mat) (D : Set Nat) (p d i : Nat) : Prop where
  prev : p < i
  size : i ≤ N.length
  height : entry N 0 p + 1 = d
  after : ∀ j, p < j → j < i → d ≤ entry N 0 j
  safe : ∀ j, Anc0 N j p → entry N 2 j = 0 ∨ j ∈ D
  gate : ∀ j ∈ D, Anc0 N j p ∧ entry N 2 j = 1 ∧
    (j = p ∨ ∃ t, Anc0 N t p ∧ entry N 0 j < entry N 0 t ∧ entry N 1 t < entry N 1 j)

def Values (N : Mat) (ρ : Valn) (p : Nat) :=
  ∀ q, Anc0 N q p → entry N 2 q = 0 → ρ.v q = natT (entry N 1 q)

def Open (N : Mat) (p : Nat) := entry N 2 p = 0

namespace Place
variable (h : Place N D p d i)
include h

theorem parent (he : entry N 0 i = d) : par N 0 i = some p := by
  rw [par0_spec,he,← h.height]
  exact ⟨h.prev,by omega,fun j hj hj' => h.height.symm ▸ h.after _ hj hj'⟩

theorem advance (hl : j ≤ N.length) (hij : i ≤ j)
    (hh : ∀ k, i ≤ k → k < j → d ≤ entry N 0 k) : Place N D p d j := by
  refine ⟨h.prev.trans_le hij,hl,h.height,?_,h.safe,h.gate⟩
  intro k hk hk'
  rcases lt_or_ge k i with h'|h'
  · exact h.after k hk h'
  exact hh k h' hk'

theorem before (he : entry N 0 i = d) (ha : Anc0 N j i) (hlt : j < i) : Anc0 N j p := by
  cases ha with
  | refl => omega
  | step hh ha => rw [h.parent he] at hh; cases hh; exact ha

theorem child (hl : i < N.length) (he : col N i = (d,r+1,0))
    (ho : Open N p ∨ r+1 < entry N 1 p) :
    Place N D i (d+1) (i+1) := by
  have hp := h.parent (e0_of_col he)
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj';omega,?_,?_⟩
  · intro j hj
    rcases hj.le.eq_or_lt with rfl|hh
    · exact .inl (e2_of_col he)
    exact h.safe _ (h.before (e0_of_col he) hj hh)
  intro j hj
  obtain ⟨ha,ht,hh⟩ := h.gate j hj
  refine ⟨.step hp ha,ht,.inr ?_⟩
  rcases hh with rfl|⟨t,ht,he',hv⟩
  · refine ⟨i,.refl _,by rw [e0_of_col he,← h.height];omega,?_⟩
    rw [e1_of_col he]
    exact ho.resolve_left (by unfold Open;omega)
  exact ⟨t,.step hp ht,he',hv⟩

theorem marker (hl : i < N.length) (he : col N i = (d,r+2,1)) (ho : Open N p) :
    Place N (insert i D) i (d+1) (i+1) := by
  have hp := h.parent (e0_of_col he)
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj';omega,?_,?_⟩
  · intro j hj
    rcases hj.le.eq_or_lt with rfl|hh
    · exact .inr (Set.mem_insert _ _)
    exact (h.safe _ (h.before (e0_of_col he) hj hh)).imp_right (Set.mem_insert_of_mem _)
  intro j hj
  rcases Set.mem_insert_iff.mp hj with rfl|hj
  · exact ⟨.refl _,e2_of_col he,.inl rfl⟩
  obtain ⟨ha,ht,hh⟩ := h.gate j hj
  obtain ⟨t,ht',hh,hv⟩ := hh.resolve_left (by unfold Open at ho;intro e;subst j;omega)
  exact ⟨.step hp ha,ht,.inr ⟨t,.step hp ht',hh,hv⟩⟩

theorem near (he : col N i = (d,r+1,0)) (ho : Open N p ∨ r+1 < entry N 1 p)
    (hp : par N 1 i = some j) (hk : k ∈ D) (hl : entry N 1 k ≤ r+1) :
    entry N 0 k < entry N 0 j := by
  obtain ⟨_,ht,hh⟩ := h.gate k hk
  obtain ⟨t,ha,hu,hv⟩ := hh.resolve_left (by
    intro e;subst k;unfold Open at ho;omega)
  obtain ⟨m,hm,_,ht'⟩ := par1_near (.step (h.parent (e0_of_col he)) ha)
    (by have := ha.le;have := h.prev;omega) (by rw [e1_of_col he];omega)
  rw [hp] at hm;cases hm
  by_cases hn : t = j
  · rwa [← hn]
  exact hu.trans (anc0_e0_lt ht' hn)

theorem no_up (he : col N i = (d,r+1,0)) (ho : Open N p ∨ r+1 < entry N 1 p)
    (hn : i+1 < N.length → Outside N D (i+1) ∨ entry N 1 (i+1) ≠ r+1) :
    upg N i = none := by
  rw [Option.eq_none_iff_forall_ne_some]
  intro j hj
  obtain ⟨m,hp,_,hc,hh⟩ := upg_spec hj
  have hv := e2_of_col hc
  have hw := e1_of_col hc
  rw [e1_of_col he] at hw
  have hx : Outside N D j := by
    rcases hh with rfl|⟨ha,_⟩
    · exact (hn (upg_succ_lt hj)).resolve_right (not_not.mpr hw)
    have hd : j < i := ha.le.lt_of_ne (by intro e;subst j;rw [e2_of_col he] at hv;omega)
    exact (h.safe _ (h.before (e0_of_col he) ha hd)).imp_right fun h => ⟨j,h,rfl,rfl⟩
  have ht := e0_of_col hc
  rcases hx with hx|⟨u,hu,h₀,h₁⟩
  · omega
  have := h.near he ho hp hu (by omega)
  omega

theorem finite (hc : Cons N ρ) (hs : SInvX N) (hf : Values N ρ p)
    (hi : i < N.length) (he : col N i = (d,r+1,0))
    (ho : Open N p ∨ r+1 < entry N 1 p) (hu : upg N i = none) : Values N ρ i := by
  intro q hq hg
  rcases hq.le.eq_or_lt with rfl|hlt
  · obtain ⟨k,hk⟩ := par1_exists hs.e00 hs.r01 (by rw [e1_of_col he]; omega : 0 < entry N 1 q)
    have ha := h.before (e0_of_col he) (anc0_of_par N 1 k q hk) (par_lt _ _ _ _ hk)
    have hv := hf k ha ((h.safe k ha).resolve_right fun hh => by
      have ht := pred_level hs hk
      rw [e1_of_col he] at ht
      exact lt_irrefl _ (h.near he ho hk hh (by omega)))
    rw [(hc _ hi).2,vRhs,e2_of_col he,if_neg (by rw [e1_of_col he];omega),if_pos rfl,
      hk,vOpt,hv,hu,pred_level hs hk]
    change sf (add _ one) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
  exact hf _ (h.before (e0_of_col he) hq hlt) hg
end Place

#print axioms Place.finite
end Ytosk.Inverse.Deep
