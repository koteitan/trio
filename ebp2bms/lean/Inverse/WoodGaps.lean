import Inverse.Exhaust

/-! # Removing all subintervals through (110)(220) -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Markers Groups
open Third (span)
open Principal (standard)
variable {D : trio.State} {P : Mat} {k : Nat} {W : List Mat}

structure Tall (P : Mat) : Prop extends Gate P where
  height : Om two ≤ Snoc.arg P
  size : 1 < P.length
  front : col P 1 = (1,1,1)

theorem high_tw {x : T} (hp : one < x) (k : Nat) : Om two ≤ tw x (k+1) := by
  have hl : two ≤ tw x k := succ_le_of_lt (tw_ge k hp)
  rcases hl.eq_or_lt with he|he
  · rw [tw,← he]; exact le_rfl
  exact (psi_lt_psi.mpr (.inl he)).le

theorem Tall.endpoint2 (h : Tall P) : standard (Woods.limit P) :=
  Woods.standard_limit h.toGate h.size h.front

theorem Tall.closed (h : Tall P) : Low.Range P (Woods.limit P) :=
  Woods.range_limit h.base.seed rfl h.height (h.big _) h.endpoint2

theorem Tall.next (h : Tall P) : standard (Graft.diag P ++ [(2,2,1)]) :=
  Sibling.lift_two h.base.seed.atomic h.size h.front h.ext

theorem start_tall (hc : Limit.Core D) (ih : Earlier D)
    (h : Between D (Snoc.first k).1 (1,1,1)) : Tall (Snoc.first k).1 := by
  have hb := initial hc ih h
  cases k with
  | zero =>
    have he := h.upper
    rw [← stem_eq] at he
    exact (seqlex_irrefl _ (TRIO.seqlex_trans (above_zero hc) he)).elim
  | succ k =>
    have he : (Snoc.first (k+1)).1 = Mlen (1+3*(k+1)) := expand_SRO_eq _
    refine ⟨hb,?_,?_,?_⟩
    · change Om two ≤ Snoc.arg (A k).1
      rw [first_arg,← tw_snoc one (k+1)]
      exact high_tw (by decide) _
    · rw [he,Mlen_length]; omega
    rw [he,Mlen_col (by omega)]; rfl

theorem pack_tall (hc : Limit.Core D) (ih : Earlier D) (h : Gap D k W) : Tall (pack k W) := by
  have hb := (branch hc ih h).1
  have hp := (base_high hc ih h).2
  have hs : standard (pack k W) := ⟨hb.base.seed.tree.data.1,hb.base.seed.tree.data.2.1⟩
  refine ⟨hb,?_,?_,?_⟩
  · rw [pack_arg hs hp]; exact high_tw (hp.arg_small.1.outer hp.arg_small.2).pos _
  · rw [pack,Layers.chain_size,Layers.size]; unfold span; omega
  rw [pack,Groups.chain,← col_take _ (by rw [Layers.stem_size]; unfold span; omega :
    1 < (stem k).length),List.take_left,stem,Mlen_col (by unfold width; omega)]; rfl

def Beyond (D : trio.State) (P : Mat) : Prop :=
  (∃ Q, D.1 = Woods.limit P ++ Q ∧ Q ≠ []) ∨
  ∃ Q, D.1 = Graft.diag P ++ (2,2,1)::Q

theorem tail (hc : Limit.Core D) (h : Tall P) (hl : TRIO.seqlex P D.1)
    {Q : Mat} (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 ∨ Beyond D P := by
  by_cases hx : TRIO.seqlex (Woods.limit P) D.1
  · have ht : TRIO.seqlex (Low.limit P) (Woods.limit P) := by
      rw [Low.limit,Woods.limit,TRIO.seqlex_append_cancel]; simp [TRIO.collt]
    right
    rcases late (TRIO.seqlex_trans ht hx) hd with ⟨R,hr,_⟩|⟨a,R,hr,ha⟩
    · rw [hr,Low.limit,Woods.limit,List.append_assoc,TRIO.seqlex_append_cancel] at hx
      simp [TRIO.collt] at hx
    rcases ha with rfl|rfl
    · left
      refine ⟨R,by rw [Woods.limit,List.append_assoc]; exact hr,?_⟩
      rintro rfl
      rw [hr,show Graft.diag P ++ [(2,2,0)] = Woods.limit P from rfl] at hx
      exact seqlex_irrefl _ hx
    exact .inr ⟨R,hr⟩
  exact .inl (h.closed D hc hl hx)

theorem complete_of_beyond
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, Tall P → Beyond D P → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, Tall (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_outside
  intro D ih hc ha hb
  have go (P : Mat) (h : Tall P) (hl : TRIO.seqlex P D.1)
      (Q : Mat) (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 :=
    (tail hc h hl hd).elim id (low D ih hc P h)
  rcases split hc ha hb with ⟨k,he⟩|⟨k,he⟩|⟨k,W,he⟩
  · apply Strip.ready he _ ih
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at he
    have hh := above_zero hc
    rw [he] at hh; exact seqlex_irrefl _ hh
  · obtain ⟨Q,hd,_⟩ := only_low hc he
    exact go _ (start_tall hc ih he) he.lower Q hd
  obtain ⟨a,Q,hd,hq⟩ := four hc he
  have ht := pack_tall hc ih he
  rcases hq with rfl|hq
  · exact go _ ht he.1.lower Q hd
  exact high D ih hc k W ht he ⟨a,Q,hd,hq⟩

#print axioms Tall.closed
#print axioms complete_of_beyond
end Ytosk.Inverse.Gaps
