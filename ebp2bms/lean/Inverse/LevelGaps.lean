import Inverse.LevelCut

/-! # Reducing the lower part of each interval to the longer staircases -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Groups Markers
open Principal (standard)
open BMRank (rank)
variable {P : Mat} {k : Nat} {W : List Mat} {D : trio.State}

structure High (P : Mat) : Prop extends Tall P where
  large : Lift.W ≤ Snoc.arg P

theorem high_tower {x : T} (hx : wT ≤ x) (k : Nat) : Lift.W ≤ tw x (k+1) := by
  have h : wT ≤ tw x k := by
    cases k with
    | zero => exact hx
    | succ k =>
      exact (show wT ≤ Om two by decide).trans (high_tw ((show one < wT by decide).trans_le hx) k)
  rcases h.eq_or_lt with h|h
  · rw [tw,← h]; exact le_rfl
  exact (psi_lt_psi.mpr (.inl h)).le

theorem start_high (hc : Limit.Core D) (ih : Earlier D)
    (h : Between D (Snoc.first k).1 (1,1,1)) : High (Snoc.first k).1 := by
  have ht := start_tall hc ih h
  refine ⟨ht,?_⟩
  cases k with
  | zero => exact (by have := ht.size; change 1 < 1 at this; omega)
  | succ k =>
    change Lift.W ≤ Snoc.arg (A k).1
    rw [first_arg,← tw_snoc one (k+1)]
    exact high_tower (by decide) _

theorem pack_high (hc : Limit.Core D) (ih : Earlier D) (h : Gap D k W) : High (pack k W) := by
  have ht := pack_tall hc ih h
  have hp := (base_high hc ih h).2
  refine ⟨ht,?_⟩
  rw [pack_arg ⟨ht.base.seed.tree.data.1,ht.base.seed.tree.data.2.1⟩ hp]
  apply high_tower
  rcases (one_le_of_ne_z hp.arg_small.2.ne').eq_or_lt with he|he
  · rw [← he]; exact le_rfl
  exact (omega_lt_omega isOT_one hp.arg_small.1.ot he).le

theorem High.closed (h : High P) : Low.Range P (Levels.limit P) :=
  Levels.range_limit h.base.seed rfl (Levels.standard_limit h.next)
    (Levels.ceiling_ot ((by decide : Levels.W3 ≤ Lift.W).trans h.large) h.base.seed (h.big _))

def Later (D : trio.State) (P : Mat) : Prop :=
  (∃ n, 3 < n ∧ TRIO.seqlex (Levels.limit P) D.1 ∧
    ¬ TRIO.seqlex (P ++ Levels.stairs n) D.1) ∨
    ∃ Q, D.1 = Levels.next P ++ Q

theorem later (hc : Limit.Core D) (h : High P) (hl : TRIO.seqlex P D.1)
    {Q : Mat} (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 ∨ Later D P := by
  by_cases hx : TRIO.seqlex (Levels.limit P) D.1
  · right
    have hv := TRIO.seqlex_trans (show TRIO.seqlex (Woods.limit P) (Levels.limit P) from
      TRIO.seqlex_prefix (by simp) _) hx
    have he : TRIO.seqlex (Low.limit P) (Woods.limit P) := by
      rw [Low.limit,Woods.limit,TRIO.seqlex_append_cancel]; simp [TRIO.collt]
    rcases late (TRIO.seqlex_trans he hv) hd with ⟨R,hr,_⟩|⟨a,R,hr,ha⟩
    · rw [hr,Low.limit,Woods.limit,List.append_assoc,TRIO.seqlex_append_cancel] at hv
      simp [TRIO.collt] at hv
    rcases ha with rfl|rfl
    · rw [show Graft.diag P ++ (2,2,0)::R = Woods.limit P ++ R by
        rw [Woods.limit,List.append_assoc]; rfl] at hr
      left
      let B : trio.State := ⟨_,h.next⟩
      have hb : rank D < rank B := by
        rw [Peel.lex,hr]
        change TRIO.seqlex (Woods.limit P ++ R) (Levels.next P)
        rw [Woods.limit,Levels.next,List.append_assoc,TRIO.seqlex_append_cancel]
        exact .inl (by simp [TRIO.collt])
      have hn : B.1 ≠ [] := by change Levels.next P ≠ []; simp [Levels.next]
      rw [BMRank.eqn B hn,Ordinal.lt_iSup_iff] at hb
      obtain ⟨n,hn'⟩ := hb
      have he : ¬ TRIO.seqlex (P ++ Levels.stairs n) D.1 := by
        rw [← Levels.stairs_eq]
        exact fun he => (Order.lt_succ_iff.mp hn').not_gt (Peel.lex.mpr he)
      refine ⟨n,?_,hx,he⟩
      by_contra! low
      rw [Levels.limit,Woods.limit,Graft.diag,List.append_assoc,List.append_assoc,
        List.singleton_append,List.singleton_append] at hx
      interval_cases n
      · exact he (by simpa [Levels.stairs])
      · exact he (TRIO.seqlex_trans (by rw [TRIO.seqlex_append_cancel]; simp [Levels.stairs, List.range_succ, TRIO.seqlex]) hx)
      · exact he (TRIO.seqlex_trans (by rw [TRIO.seqlex_append_cancel]; simp [Levels.stairs, List.range_succ, TRIO.seqlex]) hx)
      exact he hx
    exact .inr ⟨R,by rw [Levels.next,List.append_assoc]; exact hr⟩
  exact .inl (h.closed D hc hl hx)

theorem complete_of_later
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Later D P → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_outside
  intro D ih hc ha hb
  have go (P : Mat) (h : High P) (hl : TRIO.seqlex P D.1)
      (Q : Mat) (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 :=
    (later hc h hl hd).elim id (low D ih hc P h)
  rcases split hc ha hb with ⟨k,he⟩|⟨k,he⟩|⟨k,W,he⟩
  · apply Strip.ready he _ ih
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at he
    have hh := above_zero hc
    rw [he] at hh; exact seqlex_irrefl _ hh
  · obtain ⟨Q,hd,_⟩ := only_low hc he
    exact go _ (start_high hc ih he) he.lower Q hd
  obtain ⟨a,Q,hd,hq⟩ := four hc he
  have ht := pack_high hc ih he
  rcases hq with rfl|hq
  · exact go _ ht he.1.lower Q hd
  exact high D ih hc k W ht he ⟨a,Q,hd,hq⟩

#print axioms High.closed
#print axioms complete_of_later
end Ytosk.Inverse.Gaps
