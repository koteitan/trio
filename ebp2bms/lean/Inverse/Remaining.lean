import Inverse.Multiples

/-!
# Remaining cases for a rank-preserving inverse on the full domain

The condition below asks only for a subsequence of expansions, one for each
natural index of the fundamental sequence. Strict descent for all copy counts
is recovered by well-founded induction, using the prefix order of expansions.
-/

namespace Ytosk.Inverse
open T Relation Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open Witness

/-- Increasing the number of copies only appends columns. This includes
zero copies and the cases in which expansion simply deletes the last column. -/
theorem expansion_prefix (M : Mat) {i j : Nat} (h : i ≤ j) :
    ∃ L, expand M j = expand M i ++ L := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  cases M with
  | nil => exact ⟨[], rfl⟩
  | cons c M =>
    unfold expand
    simp only
    split
    · exact ⟨[], (List.append_nil _).symm⟩
    · split
      · exact ⟨[], (List.append_nil _).symm⟩
      · rw [List.range_add, List.flatMap_append, ← List.append_assoc]
        exact ⟨_, rfl⟩

theorem expansion_reach (A : trio.State) {i j : Nat} (h : i ≤ j) :
    ReflTransGen trio.Rel (trio.step A i) (trio.step A j) := by
  obtain ⟨L, e⟩ := expansion_prefix A.1 h
  by_cases hem : L = []
  · rw [hem, List.append_nil] at e
    rw [show trio.step A j = trio.step A i from Subtype.ext e]
  apply TransGen.to_reflTransGen
  by_cases he : expand A.1 i = []
  · apply reach_empty _ _ _ he
    change expand A.1 j ≠ []
    simpa [e, he] using hem
  apply Interval.reach_lex _ _ he
  change TRIO.seqlex (expand A.1 i) (expand A.1 j)
  rw [e]
  exact TRIO.seqlex_prefix hem _

namespace Remaining

/-- We can discard the whole two-row interval and every zero last column.
The exact calculation in Multiples also settles the first limit of multiples. -/
def Pending (M : Mat) : Prop :=
  3 ≤ M.length ∧ col M 1 = (1,1,1) ∧ col M (M.length - 1) ≠ (0,0,0) ∧ M ≠ Multiples.peak

/-- For each k it suffices to sandwich *one* expansion with at least k+2
copies between the k-th term of the fundamental sequence and its limit. -/
def At (M : Mat) : Prop :=
  isOT (evaluate M) = true ∧
  ∀ k : Nat, ∃ n, k+2 ≤ n ∧
    fs (evaluate M) (natT k) ≤ evaluate (expand M n) ∧
    evaluate (expand M n) < evaluate M

def Bounds : Prop := ∀ A : trio.State, Pending A.1 → At A.1

theorem outside_bounds (h : Bounds) (A : trio.State) (ho : ¬ Interval.Inside A)
    (hz : col A.1 (A.1.length - 1) ≠ (0,0,0)) : At A.1 := by
  by_cases he : A.1 = Multiples.peak
  · rw [he]; exact Multiples.peak_bounds
  have hp := Interval.outside A ho
  exact h A ⟨hp.1, hp.2, hz, he⟩

def Local (A : trio.State) : Prop :=
  isOT (evaluate A.1) = true ∧
  ∀ B : trio.State, trio.Rel B A → evaluate B.1 < evaluate A.1

theorem prefix_le {A : trio.State} (ih : ∀ B, TransGen trio.Rel B A → Local B)
    {B C : trio.State} (hr : trio.Rel B A) (hp : ReflTransGen trio.Rel C B) :
    evaluate C.1 ≤ evaluate B.1 := by
  suffices ∀ X Y, ReflTransGen trio.Rel X Y → TransGen trio.Rel Y A →
      evaluate X.1 ≤ evaluate Y.1 from this _ _ hp (.single hr)
  intro X Y h
  induction h with
  | refl => exact fun _ => le_rfl
  | tail _ h ih' =>
    intro hy
    exact le_trans (ih' (.head h hy)) ((ih _ hy).2 _ h).le


theorem local_of_bounds (h : Bounds) (A : trio.State) : Local A := by
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    by_cases hin : Interval.Inside A
    · exact ⟨Interval.standard_value hin, fun B hr =>
        Interval.desc hin hr (evaluate_val A.2.1 A.2.2) (evaluate_val B.2.1 B.2.2)⟩
    have hne : A.1 ≠ [] := by
      intro e
      apply hin; right; rw [e]; exact Interval.high_step 0
    by_cases hz : col A.1 (A.1.length - 1) = (0,0,0)
    · have hr : trio.Rel (trio.step A 0) A := ⟨hne, 0, rfl⟩
      have hot := (ih _ (.single hr)).1
      have hv := evaluate_val (trio.step A 0).2.1 (trio.step A 0).2.2
      change isOT (evaluate (expand A.1 0)) = true at hot
      change Val (expand A.1 0) (evaluate (expand A.1 0)) at hv
      rw [expand_zero_last hne hz] at hot hv
      have e := val_zero_last hne hz (evaluate_val A.2.1 A.2.2) hv hot
      unfold Local
      rw [e]
      refine ⟨isOT_succ hot, ?_⟩
      rintro _ ⟨_, n, rfl⟩
      change evaluate (expand A.1 n) < _
      rw [expand_zero_last hne hz]
      exact lt_succ_self _
    obtain ⟨hot, he⟩ := outside_bounds h A hin hz
    refine ⟨hot, ?_⟩
    rintro _ ⟨_, i, rfl⟩
    obtain ⟨n, hn, _, hlt⟩ := he i
    have hr : trio.Rel (trio.step A n) A := ⟨hne, n, rfl⟩
    exact lt_of_le_of_lt (prefix_le ih hr (expansion_reach A (show i ≤ n by omega))) hlt

theorem descent (h : Bounds) : Desc3 := by
  intro M n hs hn he
  let A : trio.State := ⟨M, hs, hn⟩
  have hl := local_of_bounds h A
  exact ⟨_, _, evaluate_val hs hn, evaluate_val (.exp n hs) (expand_ne_SRO hs n),
    hl.1, hl.2 (trio.step A n) ⟨he, n, rfl⟩⟩

theorem cofinality (h : Bounds) : EvalCof := by
  apply evalCof_of_E (descent h)
  intro M hs hn he hz x hv k
  let A : trio.State := ⟨M, hs, hn⟩
  by_cases hi : Interval.Inside A
  · rcases hi with ha | ha
    · have e : M = highM.1 := congrArg Subtype.val ha
      rw [e] at hv ⊢
      rw [val_unique hv high_val]
      have hot := (read_ot _).mpr high.2.1
      have hc : cof (readTerm high.1) = .omega := by decide
      obtain ⟨ho, hl⟩ := fs_ot_lt hot ⟨isOT_natT k, by rw [hc]; exact ⟨k, rfl⟩⟩
      exact Interval.eval_cof (A := highM) (.inl rfl) high_val ho hl
    · rw [val_unique hv (Interval.val2 ha)]
      obtain ⟨n, hl⟩ := Interval.approx ha he hz k
      exact ⟨n, _, Interval.val2 (.exp n ha), hl⟩
  obtain ⟨n, _, hl, _⟩ := (outside_bounds h A hi hz).2 k
  rw [val_unique hv (evaluate_val hs hn)]
  exact ⟨n, _, evaluate_val (.exp n hs) (expand_ne_SRO hs n), hl⟩

theorem bounds_of (hd : Desc3) (hc : EvalCof) : Bounds := by
  intro A ha
  have hv := evaluate_val A.2.1 A.2.2
  have hne : A.1 ≠ [] := List.length_pos_iff.mp (by have := ha.1; omega)
  have hot := value_ot (A := A) hd hv
  refine ⟨hot, ?_⟩
  intro k
  have hn : evaluate A.1 ≠ z := (value_nonzero (A := A) hd hv hne).ne'
  have hf : isOT (fs (evaluate A.1) (natT k)) = true ∧
      fs (evaluate A.1) (natT k) < evaluate A.1 := by
    rcases cof_of_lt_Om1 _ hot (val_lt_Om1 hv) hn with h | h
    · have e := fs_eq_fsD_of_cof_succ _ h (natT k) z
      rw [e, ← fs_eq_fsD_of_cof_succ _ h z z]
      exact fs_ot_lt hot ⟨rfl, by rw [h]⟩
    · exact fs_ot_lt hot ⟨isOT_natT k, by rw [h]; exact ⟨k, rfl⟩⟩
  obtain ⟨i, y, hy, hi⟩ := hc _ A.2.1 A.2.2 hne _ _ hv hf.1 hf.2
  let j := max i (k+2)
  have hr : trio.Rel (trio.step A j) A := ⟨hne, j, rfl⟩
  have hall (B : trio.State) (_ : TransGen trio.Rel B A) : Local B :=
    ⟨value_ot (A := B) hd (evaluate_val B.2.1 B.2.2), fun C h =>
      value_step hd (evaluate_val B.2.1 B.2.2) (evaluate_val C.2.1 C.2.2) h⟩
  rw [val_unique hy (evaluate_val (.exp i A.2.1) (expand_ne_SRO A.2.1 i))] at hi
  exact ⟨j, le_max_right _ _, le_trans hi (prefix_le hall hr (expansion_reach A (le_max_left _ _))),
    value_step hd hv (evaluate_val (trio.step A j).2.1 (trio.step A j).2.2) hr⟩

theorem bounds_iff : Bounds ↔ Desc3 ∧ EvalCof :=
  ⟨fun h => ⟨descent h, cofinality h⟩, fun h => bounds_of h.1 h.2⟩

theorem full_inverse_iff :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ Bounds :=
  rank_inverse_iff.trans bounds_iff.symm

#print axioms expansion_reach
#print axioms bounds_iff
#print axioms full_inverse_iff
end Remaining
end Ytosk.Inverse
