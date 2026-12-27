import Inverse.Remaining

/-!
# A prefix of copies of (000)(111), followed by an arbitrary two-row suffix

All values in this file use Ytosk.Val. A zero column separates the two
parts. No call to a parent or upgrade from the suffix can cross this cut.
-/
namespace Ytosk.Inverse.Blocks
open T Witness Multiples
open Googology Googology.Notation.ExBuchholz Relation
open Term (exbOT exbOT_wf)

theorem col_right (P M : Mat) (i : Nat) :
    col (P ++ M) (P.length + i) = col M i := by
  unfold col
  rw [TRIO.getD_app_right P M (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem ent_right (P M : Mat) (r i : Nat) :
    entry (P ++ M) r (P.length + i) = entry M r i := by
  unfold entry
  rw [TRIO.getD_app_right P M (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem kids (P M : Mat) (i : Nat) :
    children (P ++ M) (P.length + i) =
      (children M i).map (fun j => P.length + j) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (children_sorted _ _)
  intro j
  rw [mem_children_iff, List.mem_map]
  constructor
  · rintro ⟨hj, hp⟩
    have := par_lt _ _ _ _ hp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ j by omega)
    have hk : k < M.length := by rw [List.length_append] at hj; omega
    rw [par0_iff _ hj, TRIO.nextrel0_append_right, ← par0_iff _ hk] at hp
    exact ⟨k, mem_children_iff.mpr ⟨hk, hp⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hl, hp⟩ := mem_children_iff.mp hk
    have h : P.length + k < (P ++ M).length := by simp [hl]
    exact ⟨h, by rw [par0_iff _ h, TRIO.nextrel0_append_right, ← par0_iff _ hl]; exact hp⟩

private theorem no_upgrade (P : Mat) {M : Mat} (h : Inv2 M) {i : Nat}
    {p : Nat} (hp : par (P ++ M) 1 (P.length+i) = some (P.length+p)) :
    upg (P ++ M) (P.length+i) = none := by
  cases hu : upg (P ++ M) (P.length+i) with
  | none => rfl
  | some k =>
    obtain ⟨m, hm, hk, _⟩ := upg_spec hu
    rw [hp] at hm
    cases hm
    have := par_lt _ _ _ _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ k by omega)
    exact (upg_ne_e2z hu (by rw [ent_right, h.row2])).elim

private def shift (P : Mat) (ρ : Valn) : Valn :=
  ⟨fun i => ρ.o (P.length+i), fun i => ρ.v (P.length+i)⟩

theorem suffix_cons {P M : Mat} {ρ : Valn} (h : Inv2 M) (hc : Cons (P ++ M) ρ) :
    Cons M (shift P ρ) := by
  have clean {N : Mat} {c : Nat} (he : entry N 2 c = 0) (σ : Valn) (j : Nat) :
      cnt N σ j c = σ.o c := by
    have hu : isUpg N c = false := by
      simp only [isUpg, List.any_eq_false]
      intro k _
      simp [show upg N k ≠ some c from fun e => upg_ne_e2z e he]
    have hb : col N c ≠ bump N j := by
      intro e
      have hh : entry N 2 c = 1 := congrArg (fun a => a.2.2) e
      omega
    simp [cnt, hu, hb]
  have hn (i : Nat) : upg M i = none := by
    cases e : upg M i with
    | none => rfl
    | some k => exact (upg_ne_e2z e (h.row2 k)).elim
  intro i hi
  have hl : P.length+i < (P ++ M).length := by simp [hi]
  obtain ⟨ho, hv⟩ := hc _ hl
  constructor
  · rw [oRhs, kids P M i, List.map_map] at ho
    have he : cnt (P ++ M) ρ (P.length + i) ∘ (fun j => P.length + j) =
        cnt M (shift P ρ) i := by
      funext j
      rw [Function.comp_apply, clean (by rw [ent_right, h.row2]), clean (h.row2 j)]
      rfl
    rw [he] at ho
    exact ho
  · rw [vRhs, ent_right, ent_right, h.row2, if_pos rfl] at hv
    rw [vRhs, h.row2, if_pos rfl, hn]
    by_cases hz : entry M 1 i = 0
    · rw [if_pos hz] at hv ⊢; exact hv
    obtain ⟨p, hp, _⟩ := h.g2.f1 i (by omega)
    have hp' : par (P ++ M) 1 (P.length+i) = some (P.length+p) := by
      rw [par1_iff _ hl, TRIO.nextrel1_append_right, ← par1_iff _ hi]; exact hp
    rw [no_upgrade P h hp', hp'] at hv
    rw [hp]
    exact hv


theorem root_list (P M : Mat) : roots (P ++ M) =
    roots P ++ (roots M).map (fun i => P.length+i) := by
  unfold roots
  rw [List.length_append, List.range_add, List.filter_append, List.filter_map]
  congr 1
  · apply List.filter_congr
    intro j hj
    rw [← col_take (P ++ M) (List.mem_range.mp hj), List.take_left]
  · simp [Function.comp_def, col_right]

theorem first {M : Mat} (h : Std2 M) : col M 0 = (0,0,0) := by
  by_cases he : M = []
  · subst M; rfl
  have hh := TRIO.stps_head ((std_stts (Interval.standard h).1).resolve_left he)
  cases M <;> exact hh

theorem left_values {n : Nat} {M : Mat} {ρ : Valn} (h : Std2 M) (hne : M ≠ [])
    (hc : Cons (blocks n ++ M) ρ) :
    (roots (blocks n)).map ρ.o = List.replicate n x := by
  let P := blocks n
  have hk : col (P ++ M) P.length = (0,0,0) := (col_right P M 0).trans (first h)
  have hl : P.length < (P ++ M).length := by
    rw [List.length_append]; have := List.length_pos_iff.mpr hne; omega
  have hv := evaluate_val (M := P) (.exp n peak_std) (expand_ne_SRO peak_std n)
  obtain ⟨σ, r, hσ, hr, _⟩ := hv
  have he := take_root_agree (ρ' := σ) (rk' := r) hk hl hc
    (by rw [List.take_left]; exact hσ) (by rw [List.take_left]; exact hr)
  have ho : ∀ i ∈ roots (blocks n), ρ.o i = x := by
    intro i hi
    rw [← (he i (mem_roots.mp hi).1).1]
    rw [Multiples.roots_eq] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [List.mem_range] at hj
    exact each_root (n := n) hσ (by omega) (by omega)
  rw [List.map_congr_left ho, List.map_const', Multiples.roots_eq, List.length_map,
    List.length_range]

theorem x_single : Single x := ⟨by decide, _, _, rfl⟩

theorem suffix_lt {M : Mat} (h : Std2 M) : ev2r M < x := by
  induction h with
  | diag k => rw [← Interval.diag_step]; exact Interval.high_lt _
  | @exp M n hi ih =>
    by_cases he : M = []
    · rw [he, expand_nil']; exact z_lt_psi _ _ _
    exact lt_trans (twoRow_desc_inv (List.length_pos_iff.mpr he) (std2_inv2 hi) n).2 ih

theorem joined_sum (n : Nat) {M : Mat} (h : Std2 M) :
    (∀ t ∈ List.replicate n x ++ (roots M).map (o2r M), Single t) ∧
    (List.replicate n x ++ (roots M).map (o2r M)).Pairwise (fun a b => b ≤ a) := by
  have hi := std2_inv2 h
  have hs : ∀ t ∈ (roots M).map (o2r M), Single t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact single_o2r hi.g2 i
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with hl | hr
    · rw [List.eq_of_mem_replicate hl]; exact x_single
    · exact hs _ hr
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (.inr le_rfl), hi.rd, ?_⟩
  intro a ha b hb
  rw [List.eq_of_mem_replicate ha]
  have e := (sumN_dec _ hs hi.rd).2
  rw [← e] at hb
  exact le_trans (summands_le_head (ev2r_ot hi) b hb)
    (le_trans (head_le_self _) (suffix_lt h).le)

/-- Prefixing n copies adds H*n on the left. -/
theorem evaluate_append (n : Nat) {M : Mat} (h : Std2 M)
    (hs : Std (blocks n ++ M)) (hn : blocks n ++ M ≠ SRO) :
    evaluate (blocks n ++ M) = app (mulT x n) (ev2r M) := by
  by_cases he : M = []
  · subst M
    rw [List.append_nil, blocks_eval]
    exact (app_z_right _).symm
  obtain ⟨ρ, _, hc, _, hr⟩ := evaluate_val hs hn
  have hi := std2_inv2 h
  obtain ⟨_, hrk⟩ := rk_std (Interval.standard h).1 (Interval.standard h).2
  have hu := cons_unique (suffix_cons hi hc) (Interval.cons2 hi) hrk
  have ee : (roots (blocks n ++ M)).map ρ.o =
      List.replicate n x ++ (roots M).map (o2r M) := by
    rw [root_list, List.map_append, left_values h he hc, List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => (hu i (mem_roots.mp hi).1).1
  obtain ⟨hs', hd⟩ := joined_sum n h
  have hh : ∀ i ∈ roots (blocks n ++ M), Single (ρ.o i) := by
    intro i hi
    apply hs'
    rw [← ee]
    exact List.mem_map_of_mem hi
  rw [← hr, root_eq_roots hh (by rwa [ee]), ee, sumN_append_dec hs' hd]
  have hl : sumN (List.replicate n x) = mulT x n := by
    apply eq_of_summands
    rw [(sumN_dec _ (fun t ht => (List.eq_of_mem_replicate ht).symm ▸ x_single)
      (List.pairwise_append.mp hd).1).2, summands_mulT_eq x_single.2]
  rw [hl]; rfl


/-! ## The expansions of a concatenation -/

theorem step_append (P : Mat) (A : trio.State) (hne : A.1 ≠ []) (k : Nat) :
    expand (P ++ A.1) k = P ++ expand A.1 k := by
  have hs := (std_stts A.2.1).resolve_left hne
  rcases Nat.eq_or_lt_of_le (show 1 ≤ A.1.length from List.length_pos_iff.mpr hne) with h | h
  · rw [TRIO.Wset.stts_len_one hs h.symm]
    rw [expand_zero_last (by simp) (by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      exact col_right P [(0,0,0)] 0)]
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]
    change P = P ++ []
    simp
  rw [expand_eq_oper _ _ (by rw [List.length_append]; omega), expand_eq_oper _ _ h]
  apply TRIO.oper_append_right P _ _ h
  have hh := TRIO.stps_head hs
  generalize A.1 = M at hh ⊢
  cases M with
  | nil => rfl
  | cons c m =>
    simp only [List.headD_cons] at hh
    rw [hh]; rfl

theorem snoc (n : Nat) : mulT x (n+1) = app (mulT x n) x := by
  induction n with
  | zero => exact mulT_one x x_single.2
  | succ n ih =>
    change app x (mulT x (n+1)) = app (app x (mulT x n)) x
    rw [ih, app_assoc]

def top : trio.State := ⟨peak, peak_std, by decide⟩

def Shape (A : trio.State) : Prop :=
  A = top ∨ ∃ n : Nat, ∃ B : trio.State, Interval.Inside B ∧ A.1 = blocks n ++ B.1

theorem pieces {A : trio.State} (ha : Shape A) (hne : A.1 ≠ []) (ho : A ≠ top) :
    ∃ n : Nat, ∃ B : trio.State, Interval.Inside B ∧ B.1 ≠ [] ∧ A.1 = blocks n ++ B.1 := by
  obtain ⟨n, B, hb, e⟩ := ha.resolve_left ho
  by_cases he : B.1 = []
  · rw [he, List.append_nil] at e
    cases n with
    | zero => exact (hne e).elim
    | succ n => exact ⟨n, highM, .inl rfl, by decide, e.trans (blocks_append n)⟩
  exact ⟨n, B, hb, he, e⟩

theorem value {A B : trio.State} {n : Nat} (hb : Interval.Inside B)
    (e : A.1 = blocks n ++ B.1) :
    evaluate A.1 = app (mulT x n) (evaluate B.1) := by
  rcases hb with rfl | h
  · rw [e, ← blocks_append, blocks_eval, snoc,
      val_unique (evaluate_val highM.2.1 highM.2.2) high_val]; rfl
  have hs := A.2.1
  have hn := A.2.2
  rw [e] at hs hn ⊢
  rw [evaluate_append n h hs hn, val_unique (evaluate_val B.2.1 B.2.2) (Interval.val2 h)]

theorem step_value {A B : trio.State} {n : Nat} (hb : Interval.Inside B) (hne : B.1 ≠ [])
    (e : A.1 = blocks n ++ B.1) (i : Nat) :
    Shape (trio.step A i) ∧ evaluate (expand A.1 i) =
      app (mulT x n) (evaluate (expand B.1 i)) := by
  have he : (trio.step A i).1 = blocks n ++ (trio.step B i).1 := by
    change expand A.1 i = blocks n ++ expand B.1 i
    rw [e, step_append _ B hne]
  have hi : Interval.Inside (trio.step B i) := .inr (Interval.down hb ⟨hne, i, rfl⟩)
  exact ⟨.inr ⟨n, _, hi, he⟩, value hi he⟩

theorem std_value {A : trio.State} (ha : Shape A) : isOT (evaluate A.1) = true := by
  rcases ha with rfl | ⟨n, B, hb, e⟩
  · change isOT (evaluate peak) = true
    exact peak_bounds.1
  rw [value hb e]
  apply isOT_app_of (isOT_mulT x_single.1 x_single.2 _) (Interval.standard_value hb)
  intro q hq
  rw [summands_mulT x_single.2 n q hq]
  exact le_trans (head_le_self _) (Interval.upper hb)

theorem step {A C : trio.State} (ha : Shape A) (hr : trio.Rel C A) :
    Shape C ∧ evaluate C.1 < evaluate A.1 := by
  obtain ⟨hne, i, rfl⟩ := hr
  by_cases ho : A = top
  · subst A
    constructor
    · exact .inr ⟨i, trio.step highM 0, .inr (Interval.high_step _), (List.append_nil _).symm⟩
    change evaluate (expand peak i) < evaluate peak
    rw [exact_fs]
    exact (fs_ot_lt peak_bounds.1 ⟨isOT_natT i,
      by rw [peak_eval, Multiples.limit, cof_succ_arg]; exact ⟨_, rfl⟩⟩).2
  obtain ⟨n, B, hb, he, e⟩ := pieces ha hne ho
  obtain ⟨hs, hv⟩ := step_value hb he e i
  refine ⟨hs, ?_⟩
  change evaluate (expand A.1 i) < evaluate A.1
  rw [hv, value hb e, app_lt_app_left_iff]
  have h : trio.Rel (trio.step B i) B := ⟨he, i, rfl⟩
  exact Interval.desc hb h (evaluate_val B.2.1 B.2.2)
    (evaluate_val (trio.step B i).2.1 (trio.step B i).2.2)

theorem covers {A : trio.State} (ha : Shape A) {t : T} (hot : isOT t = true)
    (hl : t < evaluate A.1) : ∃ i, t ≤ evaluate (expand A.1 i) := by
  by_cases ho : A = top
  · subst A
    change t < evaluate peak at hl
    obtain ⟨i, hi⟩ := fs_cof_omega _ peak_bounds.1
      (by rw [peak_eval, Multiples.limit, cof_succ_arg]) t hot hl
    exact ⟨i, by change t ≤ evaluate (expand peak i); rw [exact_fs]; exact hi.le⟩
  obtain ⟨n, B, hb, he, e⟩ := pieces ha (Interval.not_empty hl) ho
  rw [value hb e] at hl
  by_cases h : t ≤ mulT x n
  · exact ⟨0, by rw [(step_value hb he e 0).2]; exact le_trans h (le_app_self _ _)⟩
  have hlt : app (mulT x n) z < t := by rw [app_z_right]; exact lt_of_not_ge h
  obtain ⟨u, rfl, _, _⟩ := between_app hlt hl.le
  rw [app_lt_app_left_iff] at hl
  obtain ⟨i, hi⟩ := Interval.can_step B hb _ (isOT_app_right hot) hl
  exact ⟨i, by rw [(step_value hb he e i).2]; exact app_le_app_left _ hi⟩

theorem blocks_shape (n : Nat) : Shape (trio.step top n) :=
  (step (A := top) (.inl rfl) (C := trio.step top n) ⟨(by change peak ≠ []; decide), n, rfl⟩).1

theorem multiples_cofinal (n : Nat) {t : T} (hot : isOT t = true) (hl : t < mulT x n) :
    ∃ i, t ≤ evaluate (expand (blocks n) i) :=
  covers (blocks_shape n) hot (by change t < evaluate (blocks n); rwa [blocks_eval])


theorem along {A B : trio.State} (ha : Shape A) (hp : TransGen trio.Rel B A) :
    Shape B ∧ evaluate B.1 < evaluate A.1 := by
  induction hp with
  | single h => exact step ha h
  | tail _ h ih =>
    obtain ⟨hs, hl⟩ := step ha h
    obtain ⟨hb, ht⟩ := ih hs
    exact ⟨hb, lt_trans ht hl⟩

theorem upper {A : trio.State} (ha : Shape A) : evaluate A.1 ≤ Multiples.limit := by
  rcases ha with rfl | ⟨n, B, hb, e⟩
  · exact peak_eval.le
  rw [value hb e]
  have hr : trio.Rel (trio.step top (n+1)) top :=
    ⟨(by change peak ≠ []; decide), n+1, rfl⟩
  have hl : evaluate (blocks (n+1)) < evaluate peak := (step (.inl rfl) hr).2
  rw [blocks_eval, snoc, peak_eval] at hl
  exact le_trans (app_le_app_left _ (Interval.upper hb)) hl.le

theorem shape_iff (A : trio.State) :
    Shape A ↔ ReflTransGen trio.Rel A top := by
  constructor
  · intro ha
    rcases Interval.reach_total top A with e | h | h
    · rw [e]
    · exact h.to_reflTransGen
    · have hl : evaluate peak < evaluate A.1 := (along ha h).2
      rw [peak_eval] at hl
      exact absurd hl (upper ha).not_gt
  · intro h
    rcases reflTransGen_iff_eq_or_transGen.mp h with e | h
    · exact .inl e.symm
    · exact (along (.inl rfl) h).1

theorem local_good {A : trio.State} (ha : Shape A) : Remaining.Local A :=
  ⟨std_value ha, fun _ hr => (step ha hr).2⟩

theorem bounds {A : trio.State} (ha : Shape A) (hne : A.1 ≠ []) : Remaining.At A.1 := by
  have hot := std_value ha
  refine ⟨hot, ?_⟩
  intro k
  have hn : evaluate A.1 ≠ z := by
    have hr : trio.Rel (trio.step A 0) A := ⟨hne, 0, rfl⟩
    exact (lt_of_le_of_lt (z_le _) (step ha hr).2).ne'
  have hf : isOT (fs (evaluate A.1) (natT k)) = true ∧
      fs (evaluate A.1) (natT k) < evaluate A.1 := by
    rcases cof_of_lt_Om1 _ hot (val_lt_Om1 (evaluate_val A.2.1 A.2.2)) hn with h | h
    · rw [fs_eq_fsD_of_cof_succ _ h (natT k) z, ← fs_eq_fsD_of_cof_succ _ h z z]
      exact fs_ot_lt hot ⟨rfl, by rw [h]⟩
    · exact fs_ot_lt hot ⟨isOT_natT k, by rw [h]; exact ⟨k, rfl⟩⟩
  obtain ⟨i, hi⟩ := covers ha hf.1 hf.2
  let j := max i (k+2)
  have hr : trio.Rel (trio.step A j) A := ⟨hne, j, rfl⟩
  exact ⟨j, le_max_right _ _, le_trans hi (Remaining.prefix_le
    (fun _ h => local_good (along ha h).1) hr (expansion_reach A (le_max_left _ _))), (step ha hr).2⟩

/-- The unresolved bounds now start strictly above the peak in matrix order. -/
def Above : Prop :=
  ∀ A : trio.State, TRIO.seqlex peak A.1 → col A.1 (A.1.length-1) ≠ (0,0,0) →
    Remaining.At A.1

theorem above_iff : Above ↔ Remaining.Bounds := by
  constructor
  · intro h A hp
    have hne : A.1 ≠ [] := List.length_pos_iff.mp (by have := hp.1; omega)
    rcases TRIO.seqlex_total peak A.1 with e | hl | hl
    · exact (hp.2.2.2 e.symm).elim
    · exact h _ hl hp.2.2.1
    exact bounds ((shape_iff A).mpr (Interval.reach_lex top A hne hl).to_reflTransGen) hne
  · intro h A hl hz
    by_cases ha : Shape A
    · exact bounds ha (by intro e; rw [e] at hl; cases hl)
    have ho : ¬ Interval.Inside A := fun hi => ha (.inr ⟨0, A, hi, rfl⟩)
    exact Remaining.outside_bounds h A ho hz

theorem rank_inverse_iff_above :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ Above :=
  Remaining.full_inverse_iff.trans above_iff.symm

#print axioms evaluate_append
#print axioms multiples_cofinal
#print axioms covers
#print axioms shape_iff
#print axioms rank_inverse_iff_above

end Ytosk.Inverse.Blocks
