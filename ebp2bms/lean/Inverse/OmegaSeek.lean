import Inverse.OmegaTrail

/-! # Locating a prefix with value larger than all its own proper prefixes -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

open Term (exbOT)
open Locate
variable {D : trio.State} {a : exbOT.State} {c : Cursor}

def PeakPrefix (M : Mat) := ∀ i, i < M.length → evaluate (M.take i) < evaluate M

theorem PeakPrefix.visit {P M : Mat} {j : Nat} {c : Cursor} (h : PeakPrefix P) (he : (expand M j).take P.length = P)
    (hc : c.Valid) (ht : c.top = M) (hl : c.size < P.length) :
    Visit (compareTerm (evaluate P)) c P := by
  have hm : P.length ≤ (expand M j).length := by
    have hh := congrArg List.length he
    rw [List.length_take] at hh;omega
  have hh : c.pivot = P.take (c.size+1) := by
    rw [stream_eq hc ht (hl.trans_le hm)]
    exact (by rw [List.take_take,min_eq_left hl] : ((expand M j).take P.length).take (c.size+1) =
      (expand M j).take (c.size+1)) |>.symm.trans (by rw [he])
  rcases (show c.size+1 ≤ P.length from hl).eq_or_lt with e|e
  · rw [e,List.take_length] at hh
    generalize hv : evaluate P = x
    rw [← hh]
    exact .here (by rw [compareTerm,hh,if_pos hv])
  exact .right (lt_test (by rw [hh];exact h _ e)) (h.visit he hc.right.1 ht e)
termination_by P.length-c.size
decreasing_by change _ - (c.size+1) < _;omega

theorem PeakPrefix.found (h : PeakPrefix P) (he : (expand M j).take P.length = P)
    (hj : 0 < j) (hp : Found (compareTerm (evaluate M)) M) (hv : live M)
    (hl : M.length-1 < P.length) (hu : evaluate P < evaluate M) :
    Found (compareTerm (evaluate P)) P := by
  apply enter hp _ hu hv (fun d hd ht hs => h.visit he hd ht (by rw [hs];exact hl))
  intro i hi
  have ht : P.take i = M.take i := by
    calc
      _ = ((expand M j).take P.length).take i := congrArg (List.take i) he.symm
      _ = _ := by
        rw [List.take_take,min_eq_left (by omega),Cursor.keep (show 1 ≤ j from hj)
          (by rw [expand_one,List.length_take];omega),expand_one,List.take_take,min_eq_left (by omega)]
  rw [← ht];exact h i (by omega)

theorem hit_eval (h : Hit a D) : evaluate D.1 = readTerm a.1 :=
  val_unique (evaluate_val D.2.1 D.2.2) h.sound

theorem hit_found (h : Hit a D) : Found (compareTerm (evaluate D.1)) D.1 := by
  rw [hit_eval h];exact h

theorem sub_live (n k : Nat) : live (stepState n k).1 := by
  have h : 1 < (runs 0 0 (n+1) (k+1)).length := by rw [runs_next];simp;omega
  intro he
  have hh := high (d := 0) (r := 0) (n := n+1) (k := k)
    (by omega : 0 < (runs 0 0 (n+1) (k+1)).length-1) (by omega)
  exact hh.ne' (e0_of_col he)

theorem trail_peak (n k j : Nat) : PeakPrefix (expand (stepState n k).1 (j+1)) :=
  fun _ h => trail_bound h

theorem trail_drop (n k j : Nat) :
    evaluate (expand (stepState n k).1 (j+1)) < evaluate (stepState n k).1 := by
  rw [trail_value,hit_eval (sub_hit _ _),sub_eq]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,by simpa using (finish_partial n 0 j k).lt⟩)

theorem trail_found (n k j : Nat) :
    Found (compareTerm (evaluate (expand (stepState n k).1 (j+1)))) (expand (stepState n k).1 (j+1)) := by
  cases j with
  | zero =>
    cases k with
    | zero =>
      rw [show expand (stepState n 0).1 1 = cell 0 0 n by
        change expand (runs _ _ _ _) _ = _
        rw [expand_runs,trail_zero,train_next,show train _ _ _ 0 = [] from rfl,List.append_nil]]
      exact (row_path n).found
    | succ k =>
      have he : (stepState n (k+1)).1 = expand (top (n+1)) (k+2) := (expand_top _ _).symm
      apply (trail_peak n (k+1) 0).found (M := (matrixAt (n+1)).1) (j := k+2) _
        (by omega) (hit_found (hit _)) (live_top _) _
      · apply (trail_drop _ _ _).trans
        rw [hit_eval (sub_hit _ _),sub_eq,hit_eval (hit _)]
        rw [show readTerm (source (n+1)).1 = term wT (n+1+1) from step_value (next omegaIndex) omegaIndex rfl _]
        have hx := (Normal.omega_ot (top_data (n+1)).2.ot (limit_seq (n+1) 0).1 (k+2)).2
        rw [(limit_seq _ _).2] at hx
        exact hx
      · change (expand (top (n+1)) (k+2)).take _ = _
        rw [← he,expand_one,List.length_take,min_eq_left (by omega)]
      change (top (n+1)).length-1 < _
      rw [expand_one,he,expand_top,runs_next,runs_next]
      simp [top];omega
  | succ j =>
    apply (trail_peak n k (j+1)).found List.take_length (by omega)
      (hit_found (sub_hit n k)) (sub_live _ _) _ (trail_drop _ _ _)
    have hh := Cursor.growth (stepState n k).2.1 (sub_live n k) (by omega : 1 < j+2)
    simpa [expand_one] using hh

#print axioms trail_found

theorem window_eq (n k j : Nat) :
    window n k j = expand (stepState n k).1 (j+2) ++ [(k+(n+3)*(j+2),k,0)] := by
  rw [show (stepState n k).1 = runs 0 0 (n+1) (k+1) from rfl,
    expand_runs,trail,window,capped,Nat.zero_add,List.append_assoc]

theorem window_peak (n k j : Nat) : PeakPrefix (window n k j) := by
  intro i hi
  rw [window_eq,List.length_append,List.length_singleton] at hi
  have hl : i ≤ (expand (stepState n k).1 (j+2)).length := by omega
  have hu : evaluate (expand (stepState n k).1 (j+2)) < evaluate (window n k j) := by
    rw [(window_body _ _ _).eval (window_std _ _ _) (exact_ot _ _ _),← actual]
    exact (between n k j).2
  apply lt_of_le_of_lt _ hu
  rw [window_eq,List.take_append_of_le_length hl]
  rcases hl.eq_or_lt with he|he
  · rw [he,List.take_length]
  exact (trail_bound he).le

theorem second_hit (n k j : Nat) : Hit (exbOT.step (sub n k) j) (second n k j) := by
  cases j with
  | zero => rw [first_term];exact child_hit _ _
  | succ j =>
    have he := val_unique (evaluate_val (second n k (j+1)).2.1 (second n k (j+1)).2.2) (second_val n k (j+1))
    rw [Hit,← he]
    apply (window_peak n k j).found (M := (stepState n k).1) (j := j+3)
      (take_window _ _ _) (by omega) (hit_found (sub_hit n k)) (sub_live n k)
    · have hl := Cursor.growth (stepState n k).2.1 (sub_live _ _) (by omega : 1 < j+2)
      have hl' : (stepState n k).1.length-1 < (expand (stepState n k).1 (j+2)).length := by
        simpa [expand_one] using hl
      rw [window_eq,List.length_append];omega
    apply lt_trans _ (trail_drop n k (j+2))
    rw [(window_body _ _ _).eval (window_std _ _ _) (exact_ot _ _ _),← actual]
    exact (between n k (j+1)).1

theorem trail_hit (n k j : Nat) : ∃ a, Hit a (trio.step (stepState n k) j) := by
  cases j with
  | zero =>
    cases k with
    | zero =>
      refine ⟨Witness.num 0,?_⟩
      change Found (compareTerm z) (expand (runs 0 0 (n+1) (0+1)) 0)
      rw [expand_runs]
      exact found_iff.mpr (.inl ⟨rfl,rfl⟩)
    | succ k =>
      refine ⟨sub n k,?_⟩
      have he : trio.step (stepState n (k+1)) 0 = stepState n k := by
        apply Subtype.ext
        change expand (runs 0 0 (n+1) (k+2)) 0 = _
        rw [expand_runs,trail,show train _ _ _ 0 = [] from rfl,List.append_nil];rfl
      rw [he];exact sub_hit _ _
  | succ j =>
    apply roundTrip_iff.mp
    rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
    refine ⟨?_,trail_found n k j⟩
    change isOT (evaluate (expand (stepState n k).1 (j+1))) = true
    rw [trail_value];exact (finish_partial _ _ _ _).ot

theorem sub_closed (n k : Nat) : Locate.Closed (sub n k) (stepState n k) := by
  constructor
  · rintro _ ⟨_,j,rfl⟩;exact ⟨_,second_hit _ _ _⟩
  rintro _ ⟨_,j,rfl⟩;exact trail_hit _ _ _

#print axioms second_hit
#print axioms sub_closed
end Ytosk.Inverse.Index.OmegaTower

