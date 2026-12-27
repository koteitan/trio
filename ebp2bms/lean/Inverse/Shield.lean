import Inverse.PierGaps

/-! # Row-one parents below a marker with descendants of index one -/
namespace Ytosk.Inverse.Nested
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R L : Mat} {d r i j p n s k D q : Nat} {x y a b c : T} {ρ : Valn}

/-- An outside marker lies no deeper than the enclosing marker. -/
def Outside (N : Mat) (D j : Nat) :=
  entry N 2 j = 0 ∨ entry N 0 j ≤ D ∧ 2 ≤ entry N 1 j

structure Place (N : Mat) (D p d i : Nat) : Prop where
  prev : p < i
  size : i ≤ N.length
  height : entry N 0 p + 1 = d
  after : ∀ j, p < j → j < i → d ≤ entry N 0 j
  base : D < d
  safe : ∀ j, Anc0 N j p → Outside N D j
  zero : ∀ j, Anc0 N j p → entry N 1 j = 0 → j = 0
  gate : 0 < D → D < entry N 0 p →
    ∃ t, Anc0 N t p ∧ D < entry N 0 t ∧ entry N 1 t = 1

def Values (N : Mat) (ρ : Valn) (D p : Nat) :=
  ∀ q, Anc0 N q p → q = 0 ∨ D < entry N 0 q → ρ.v q = natT (entry N 1 q)

def Open (N : Mat) (D p : Nat) := D = 0 ∨ D < entry N 0 p

namespace Place
variable (h : Place N D p d i)
include h

theorem parent (he : entry N 0 i = d) : par N 0 i = some p := by
  rw [par0_spec,he,← h.height]
  exact ⟨h.prev,by omega,fun j hj hj' => h.height.symm ▸ h.after _ hj hj'⟩

theorem advance (hl : j ≤ N.length) (hij : i ≤ j)
    (hh : ∀ k, i ≤ k → k < j → d ≤ entry N 0 k) : Place N D p d j := by
  refine ⟨h.prev.trans_le hij,hl,h.height,?_,h.base,h.safe,h.zero,h.gate⟩
  intro k hk hk'
  rcases lt_or_ge k i with h'|h'
  · exact h.after k hk h'
  exact hh k h' hk'

theorem before (he : entry N 0 i = d) (ha : Anc0 N j i) (hlt : j < i) : Anc0 N j p := by
  cases ha with
  | refl => omega
  | step hh ha => rw [h.parent he] at hh; cases hh; exact ha

theorem child (hl : i < N.length) (he : col N i = (d,r+1,0)) (ho : Open N D p ∨ r = 0) :
    Place N D i (d+1) (i+1) := by
  have hp := h.parent (e0_of_col he)
  have hd := h.base
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj'; omega,by omega,?_,?_,?_⟩
  · intro j hj
    rcases hj.le.eq_or_lt with rfl|hh
    · exact .inl (e2_of_col he)
    exact h.safe _ (h.before (e0_of_col he) hj hh)
  · intro j hj hz
    rcases hj.le.eq_or_lt with rfl|hh
    · rw [e1_of_col he] at hz; omega
    exact h.zero _ (h.before (e0_of_col he) hj hh) hz
  intro hd' _
  rcases ho with (hz|hh)|rfl
  · omega
  · obtain ⟨t,ha,ht,he⟩ := h.gate hd' hh
    exact ⟨t,.step hp ha,ht,he⟩
  exact ⟨i,.refl i,by rw [e0_of_col he];omega,e1_of_col he⟩

theorem marker (hl : i < N.length) (he : col N i = (d,r+2,1)) :
    Place N d i (d+1) (i+1) := by
  have hd := h.base
  refine ⟨by omega,hl,by rw [e0_of_col he],by intro j hj hj'; omega,by omega,?_,?_,?_⟩
  · intro j hj
    rcases hj.le.eq_or_lt with rfl|hh
    · exact .inr ⟨(e0_of_col he).le,by rw [e1_of_col he];omega⟩
    rcases h.safe _ (h.before (e0_of_col he) hj hh) with hz|⟨hu,hv⟩
    · exact .inl hz
    exact .inr ⟨by omega,hv⟩
  · intro j hj hz
    rcases hj.le.eq_or_lt with rfl|hh
    · rw [e1_of_col he] at hz; omega
    exact h.zero _ (h.before (e0_of_col he) hj hh) hz
  rw [e0_of_col he];omega

theorem near (hs : SInvX N) (he : col N i = (d,r+1,0)) (ho : Open N D p ∨ r = 0)
    (hp : par N 1 i = some j) : j = 0 ∧ r = 0 ∨ D < entry N 0 j := by
  have ha := h.before (e0_of_col he) (anc0_of_par N 1 j i hp) (par_lt _ _ _ _ hp)
  have hx := pred_level hs hp
  rw [e1_of_col he] at hx
  by_cases hr : r = 0
  · exact .inl ⟨h.zero _ ha (by omega),hr⟩
  right
  rcases ho.resolve_right hr with rfl|hh
  · by_contra! h'
    have := hs.r01 j (by omega); omega
  by_cases hz : D = 0
  · by_contra! h'
    have := hs.r01 j (by omega); omega
  obtain ⟨t,ha,hl,hv⟩ := h.gate (by omega) hh
  obtain ⟨m,hm,_,ht⟩ := par1_near (Anc0.step (h.parent (e0_of_col he)) ha)
    (by have := ha.le;have := h.prev;omega) (by rw [e1_of_col he];omega)
  rw [hp] at hm; cases hm
  by_cases hn : t = j
  · rwa [← hn]
  exact hl.trans (anc0_e0_lt ht hn)

theorem no_up (hs : SInvX N) (hl : i < N.length) (he : col N i = (d,r+1,0))
    (ho : Open N D p ∨ r = 0)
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
    exact (h.child hl he ho).safe _ ha
  have ht := e0_of_col hc
  rcases h.near hs he ho hp with ⟨_,hr⟩|hu <;> unfold Outside at hx <;> omega

theorem finite (hc : Cons N ρ) (hs : SInvX N) (hf : Values N ρ D p)
    (hi : i < N.length) (he : col N i = (d,r+1,0))
    (ho : Open N D p ∨ r = 0) (hu : upg N i = none) : Values N ρ D i := by
  intro q hq hg
  rcases hq.le.eq_or_lt with rfl|hlt
  · obtain ⟨k,hk⟩ := par1_exists hs.e00 hs.r01 (by rw [e1_of_col he]; omega : 0 < entry N 1 q)
    have hv := hf k (h.before (e0_of_col he) (anc0_of_par N 1 k q hk) (par_lt _ _ _ _ hk))
      ((h.near hs he ho hk).imp_left And.left)
    rw [(hc _ hi).2,vRhs,e2_of_col he,if_neg (by rw [e1_of_col he]; omega),if_pos rfl,
      hk,vOpt,hv,hu,pred_level hs hk]
    change sf (add _ one) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
  exact hf _ (h.before (e0_of_col he) hq hlt) hg
end Place
end Ytosk.Inverse.Nested
