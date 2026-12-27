import Inverse.MarchRead
import Inverse.LocateSecond

/-! # Prefixes of the repeated (111)(210) block -/
namespace Ytosk.Inverse.March
open T Levels Forest Graft
open Stack (Tree Roots)
open Principal (standard)
open Mountain (upper row bare weight)
open Ramp (ridge prior)
open Port (core)
open Locate (Readable Line roundTrip)
variable {n k i j d r : Nat} {x y a b : T} {M N : Mat}

def top : trio.State := ⟨[(0,0,0),(1,1,1),(2,1,0),(2,0,0)],Locate.accepts_iff.mp (by decide)⟩
def ceiling := psi z (upper (app Lift.W one)) z
def line (k : Nat) := base (chain 1 0 k)
def tail (k : Nat) := line (k+1) ++ [(1,1,1)]
def value (k : Nat) := psi z (carry k (prior 0)) z
def mark (k : Nat) := psi z (mulT ridge (k+1)) z

theorem top_value : evaluate top.1 = ceiling := by decide

theorem child (n : Nat) : expand top.1 n = line n := by
  have hp : par top.1 (TRIO.srow top.1 (top.1.length-1)) (top.1.length-1) = some 1 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp top.1 1 2 0 0 n = _
  have hg (j : Nat) : TRIO.gcopy top.1 1 2 0 0 j = core 1 0 := by
    simp [TRIO.gcopy,List.range'_succ];rfl
  have he : (List.range n).flatMap (fun _ => core 1 0) = chain 1 0 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,chain_end];simp
  simp only [TRIO.gexp,TRIO.gcopies,hg,he]
  rfl

theorem std (k : Nat) : standard (line k) := by
  rw [← child];exact ⟨.exp _ top.2.1,expand_ne_SRO top.2.1 _⟩

theorem append (k : Nat) : line (k+1) = line k ++ core 1 0 := by
  rw [line,chain_end];rfl

theorem after (k : Nat) : line (k+2) = tail k ++ [(2,1,0)] := by
  rw [append,tail,List.append_assoc];rfl

theorem before (k : Nat) : standard (tail k) := by
  have hh := std (k+2)
  rw [after] at hh
  simpa using Sibling.take (i := (tail k).length) hh

theorem mult_ot (k : Nat) : isOT (mulT ridge k) = true :=
  isOT_mulT Ramp.ridge_ot ⟨_,_,rfl⟩ k

theorem mult_root (k : Nat) : isOT (psi z (mulT ridge k) z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,mult_ot _,rfl,z_le _,?_⟩
  induction k with
  | zero => simp [mulT,comps]
  | succ k ih =>
    intro q hq
    rw [mulT,comps_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (comps_lt Climb.ot _ hq).trans_le (le_app_self _ _)
    apply (ih _ hq).trans_le
    rw [mulT_succ'];exact le_app_self _ _

theorem carry_root (h : isOT (psi z x z) = true) (hl : head x ≤ ridge) (k : Nat) :
    isOT (psi z (carry k x) z) = true := by
  have ho : isOT (carry k x) = true := by
    apply isOT_app_of (mult_ot _) (isOT_arg h)
    intro q hq;rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact hl
  refine isOT_psi_iff.mpr ⟨rfl,ho,rfl,z_le _,?_⟩
  intro q hq
  rw [carry,comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt (mult_root _) _ hq).trans_le (le_app_self _ _)
  apply (comps_lt h _ hq).trans_le
  rw [carry,← add_eq_app ho]
  exact add_le_add_right _ (mult_ot _) (isOT_arg h) (z_le _)

theorem prior_lt (r : Nat) : prior r < ridge :=
  Nested.upper_mono (Normal.small_node r z)
theorem prior_ot (k r : Nat) : isOT (psi z (carry k (prior r)) z) = true :=
  carry_root (Ramp.prior_root r) (prior_lt r).le k

theorem empty (d : Nat) : Deep.Reading d [] z := by
  simpa [lift_nil] using Deep.ground Normal.empty_tree d

theorem line_read (k : Nat) : Read 0 0 (chain 1 0 (k+1)) (carry k (prior 0)) := by
  simpa using run_read (k := k) (r := 0) (empty 1) (by simpa using isOT_arg (prior_ot k 0))

theorem tail_read (k : Nat) : Read 0 0 (chain 1 0 (k+1) ++ [(1,1,1)]) (mulT ridge (k+1)) := by
  have hh : weight (bare 0) = z := rfl
  have ht := flagged_read (k := k) (r := 0) (n := 0) (empty 1) (by
    rw [hh,carry,app_z_right,app_z_right];exact mult_ot _)
  rw [hh,carry,app_z_right,app_z_right,List.append_nil] at ht
  exact ht

theorem line_roots (k : Nat) : Roots (line (k+1)) (value k) :=
  (line_read k).roots (std _) (prior_ot k 0)
theorem tail_roots (k : Nat) : Roots (tail k) (mark k) :=
  (tail_read k).roots (before _) (mult_root _)

theorem eval_line (k : Nat) : evaluate (line (k+1)) = value k :=
  (line_roots k).value (std _).1 (std _).2
theorem eval_tail (k : Nat) : evaluate (tail k) = mark k :=
  (tail_roots k).value (before _).1 (before _).2

theorem value_lt (k : Nat) : value k < mark k := by
  rw [value,mark,mulT_succ']
  exact wrap_lt _ (prior_lt _)
theorem mark_lt (k : Nat) : mark k < value (k+1) := by
  apply psi_lt_psi_z_iff.mpr
  right
  refine ⟨rfl,?_⟩
  exact (app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))

theorem below (k : Nat) : mark k < ceiling :=
  psi_lt_psi_z_iff.mpr (.inr ⟨rfl,mulT_lt (x := ridge) (by decide) ⟨_,_,rfl⟩ (by decide) _⟩)


theorem snoc {c : Nat × Nat × Nat} (h : Line k M) (hr : Readable (M++[c]))
    (hl : evaluate M < evaluate (M++[c])) (hu : evaluate (M++[c]) < Markers.top k) :
    Line k (M++[c]) := by
  have he (i : Nat) (hi : i ≤ M.length) : (M++[c]).take i = M.take i :=
    List.take_append_of_le_length hi
  constructor
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    have hh : i ≤ M.length := by simp at hi;omega
    rw [he _ hh];exact h.read _ hh
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    have hh : i ≤ M.length := by simp at hi;omega
    rw [he _ hh];exact h.small _ hh
  intro i hi
  rcases (show i ≤ M.length by simp at hi;omega).eq_or_lt with rfl|hh
  · rw [List.take_left,show M.length+1 = (M++[c]).length by simp,List.take_length];exact hl
  rw [he _ hh.le,he _ hh];exact h.step _ hh

theorem rise (h : Line 0 (line (k+1))) : Line 0 (tail k) := by
  have hr : Readable (tail k) := ⟨before k,by rw [eval_tail];exact tail_roots k⟩
  apply snoc h hr
  · change evaluate (line (k+1)) < evaluate (tail k)
    rw [eval_line,eval_tail];exact value_lt _
  change evaluate (tail k) < _
  rw [eval_tail];exact (below _).trans (by decide)

theorem increasing (k : Nat) : Line 0 (line (k+1)) := by
  induction k with
  | zero =>
    have hh : Line 0 (line 0) := by
      have h := Locate.first_line 0
      refine ⟨?_,?_,?_⟩
      · intro i hi
        change i ≤ 1 at hi
        interval_cases i
        · exact h.read 0 (by decide)
        exact h.read 1 (by decide)
      · intro i hi
        change i ≤ 1 at hi
        interval_cases i <;> decide
      intro i hi
      change i < 1 at hi
      interval_cases i;decide
    have h1 : Line 0 (line 0 ++ [(1,1,1)]) :=
      snoc hh (Locate.first_readable 2) (by decide) (by decide)
    exact snoc h1 (c := (2,1,0)) (show Readable (line 1) from
      ⟨std 1,by rw [eval_line];exact line_roots 0⟩) (by decide) (by decide)
  | succ k ih =>
    have hr : Readable (line (k+2)) := ⟨std _,by rw [eval_line];exact line_roots _⟩
    rw [after] at hr ⊢
    apply snoc (rise ih) hr
    · rw [← after,eval_line,eval_tail];exact mark_lt _
    rw [← after,eval_line]
    exact (value_lt _).trans ((below _).trans (by decide))

open Locate (Found compareTerm)
theorem visit (k : Nat) (hi : i ≤ (line (k+1)).length) :
    Found (compareTerm (evaluate ((line (k+1)).take i))) ((line (k+1)).take i) := by
  by_cases hh : i ≤ 3
  · change i ≤ 3 at hh
    have he : (line (k+1)).take i = (line 1).take i := by
      rw [← child,← child,Locate.Cursor.keep (show 1 ≤ k+1 by omega) (by exact hh)]
    rw [he]
    interval_cases i <;> apply Locate.found_bounded.mpr <;> decide
  have h : Line 0 (expand top.1 (k+1)) := by rw [child];exact increasing _
  rw [← child] at hi ⊢
  apply Locate.enter_line (P := top.1) (n := k+1) (k := 0) _ _ _ (by omega) h (by exact Nat.lt_of_not_ge hh) hi
  · exact Locate.found_bounded.mpr (by decide)
  · intro j hj
    change j < 4 at hj
    interval_cases j <;> decide
  · rw [top_value]
    have he := (value_lt k).trans (below k)
    rw [← eval_line,← child] at he
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    have ht := h.lt hi le_rfl
    rw [List.take_length] at ht;exact ht.trans he

theorem prefix_roundTrip (n i : Nat) : roundTrip ((expand top.1 n).take i) = true := by
  rw [child]
  cases n with
  | zero => cases i <;> simp [line,base,chain] <;> decide
  | succ k =>
    have ht (j : Nat) (hj : j ≤ (line (k+1)).length) : roundTrip ((line (k+1)).take j) = true := by
      rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← Locate.found_bounded]
      exact ⟨((increasing k).read _ hj).values.ot,visit k hj⟩
    rcases le_total i (line (k+1)).length with hi|hi
    · exact ht i hi
    rw [List.take_of_length_le hi];simpa using ht _ le_rfl


theorem top_seq (k : Nat) : fs ceiling (natT (k+1)) = mark k := by
  rw [ceiling,(Normal.omega_psi z (show cof (upper (app Lift.W one)) = .omega by decide) _).2,
    upper,fs_succ_arg];rfl

theorem sandwich (k : Nat) :
    fs (evaluate top.1) (natT (k+1)) < evaluate (expand top.1 (k+2)) ∧
    evaluate (expand top.1 (k+2)) < fs (evaluate top.1) (natT (k+2)) := by
  rw [top_value,child,eval_line,top_seq,top_seq]
  exact ⟨mark_lt _,value_lt _⟩

theorem bounds : Remaining.At top.1 := by
  refine ⟨by decide,fun k => ⟨k+2,le_rfl,?_⟩⟩
  have hh := sandwich k
  have hc : cof (evaluate top.1) = .omega := by decide
  exact ⟨((Nested.increasing hc (by omega : k < k+1)).trans hh.1).le,hh.2.trans
    (Normal.omega_ot (by decide) hc _).2⟩

#print axioms bounds
#print axioms eval_line
#print axioms eval_tail
#print axioms prefix_roundTrip
end Ytosk.Inverse.March
