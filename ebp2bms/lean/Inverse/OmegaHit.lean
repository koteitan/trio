import Inverse.OmegaCap

/-! # Prefix search at arbitrary tower height and at the omitted zeroth step -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

open Locate
open Sibling (Copy copy)
open Term (exbOT)
open Extension (member_dom output)
variable {c : Cursor} {x : T}

theorem row_eq (n : Nat) : expand (matrix (next omegaIndex)) (n+1) = base (n+1) :=
  shape_row (next omegaIndex) omegaIndex rfl (by decide) (by decide) n

theorem row_path (n : Nat) : Trace 0 (base (n+1)) := by
  rw [← row_eq]
  exact row_trace (next omegaIndex) omegaIndex rfl (by decide) (by decide) _

theorem base_lt (n : Nat) (hn : 0 < n) : evaluate (base n) < term wT n := by
  cases n with
  | zero =>
    omega
  | succ n =>
    have h := (sandwich (next omegaIndex) omegaIndex rfl (by decide) (by decide) n).2
    rw [step_value _ _ rfl,row_eq] at h
    exact h

theorem live_cap (n i r : Nat) : live (cap n i r) := by
  rw [live,cap_len,show n+3-1 = n+2 by omega,last_col];simp

theorem lower (hi : i ≤ n) : Copy (cap n i 1) (base n) 0 (i+2) 0 := by
  apply copy (i := 1) (Sibling.row _ _)
  · rw [len];exact last_one hi
  · simp
  · rfl
  · rfl

theorem prev (hi : i ≤ n) : Copy (cap n i 0) (base n) (i+1) 0 0 := by
  apply copy (i := 0) (Sibling.row _ _)
  · rw [len];exact last_par hi _
  · simp
  · rfl
  · rfl

theorem pivot (hc : c.Valid) (he : c.top = cap n i r) (hs : c.size = n+2)
    {q a b : Nat} {u : Nat × Nat × Nat} (h : Copy (cap n i r) (base n) q a b)
    (hu : col (cap n i r) q = u) :
    c.pivot = base n ++ [(u.1+a,u.2.1+b,u.2.2)] := by
  have ht : Principal.standard (cap n i r) := by
    refine ⟨he ▸ hc.std,?_⟩
    intro hh
    have hl := congrArg List.length hh
    rw [cap_len] at hl
    change n+3 = 5 at hl
    obtain rfl : n = 2 := by omega
    have he' := congrArg (fun M => entry M 2 2) hh
    contradiction
  have hh := (h.first ht hu).1
  rw [len] at hh
  rw [stream_eq (n := 2) hc he (by
    rw [hs,← len]
    have := h.pos
    exact (h.after (by omega : 0 < (base n).length-q)).1),hs,hh]

theorem begin_search (hl : evaluate (base n) < x) (hu : x < evaluate (cap n n 1))
    (h : ∀ d : Cursor, d.Valid → d.top = cap n n 1 → d.size = n+2 →
      Visit (compareTerm x) d M) : Found (compareTerm x) M := by
  have hb := row_path n
  rw [append] at hb
  refine enter hb.found ?_ hu (live_cap _ _ _) (fun d hd he hs => h d hd he (by simpa using hs))
  intro i hi
  have hh : i ≤ (base n).length := by rw [len];rw [cap_len] at hi;omega
  have he : (cap n n 1).take (base n).length = base n := List.take_left
  apply lt_of_le_of_lt _ hl
  rcases hh.eq_or_lt with e|e
  · exact le_of_eq (by rw [e,he])
  have hg := hb.line.lt e (by simp)
  rw [he] at hg;exact hg.le

theorem cap_gt (hi : i ≤ n) (hr : r ≤ 1) (hs : Principal.standard (cap n i r)) :
    term wT n < evaluate (cap n i r) := by
  rw [cap_eval hi hr hs]
  simpa [Nat.sub_add_cancel hi] using result_gt (n-i) i r

theorem descend (hi : i ≤ n+1) (hc : c.Valid) (he : c.top = cap (n+1) i 1)
    (hs : c.size = n+1+2) :
    Visit (compareTerm (term wT (n+1))) c (top n) := by
  induction i generalizing c with
  | zero =>
    have h : c.pivot = cap (n+1) 0 0 := pivot hc he hs (lower hi) (u := (0,0,0)) rfl
    have hl : live c.pivot := h.symm ▸ live_cap _ _ _
    have hl' := hc.left hl
    have h' : c.left.pivot = top n := pivot hl' h hs (prev hi) (u := (1,1,1)) rfl
    rw [← h']
    refine .left (gt_test ?_) hl (.here (by rw [h',compareTerm,value,if_pos rfl]))
    have hu := hc.pivot_std
    rw [h] at hu ⊢
    exact cap_gt hi (by decide) hu
  | succ i ih =>
    have h : c.pivot = cap (n+1) (i+1) 0 := by simpa [cap] using pivot hc he hs (lower hi) (u := (0,0,0)) rfl
    have hl : live c.pivot := h.symm ▸ live_cap _ _ _
    have hl' := hc.left hl
    have h' : c.left.pivot = cap (n+1) i 1 :=
      pivot hl' h hs (prev hi) (by simpa using spine hi (i+1) 0 : col _ _ = (i+2,1,0))
    have hh : live c.left.pivot := h'.symm ▸ live_cap _ _ _
    refine .left (gt_test ?_) hl (.left (gt_test ?_) hh (ih (by omega) (hl'.left hh) h' hs))
    · have hu := hc.pivot_std
      rw [h] at hu ⊢
      exact cap_gt hi (by decide) hu
    have hu := hl'.pivot_std
    rw [h'] at hu ⊢
    exact cap_gt (by omega) (by decide) hu

theorem hit (n : Nat) : Hit (source n) (matrixAt n) := by
  have h : readTerm (source n).1 = term wT (n+1) := step_value (next omegaIndex) omegaIndex rfl _
  rw [Hit,h]
  have hs := (row_path (n+1)).line.last.1
  rw [append] at hs
  exact begin_search (base_lt _ (by omega)) (cap_gt le_rfl le_rfl hs)
    (fun d hd he hs => descend le_rfl hd he hs)

theorem run (n : Nat) : Locate.run (source n).1 (budget (top n).length) = some (top n) :=
  Locate.run_iff.mp (hit n)

theorem first_std (n : Nat) : Principal.standard (cap n n 0) := by
  have h := (row_path n).line.last.1
  rw [append] at h
  simpa [cap] using ((lower le_rfl).first h (show col (cap n n 1) 0 = (0,0,0) from rfl)).2

def first (n : Nat) : trio.State := ⟨cap n n 0,first_std n⟩

theorem first_hit (n : Nat) :
    Hit (exbOT.step (source n) 0) (first n) := by
  have he : readTerm (exbOT.step (source n) 0).1 = result 0 n 0 := by
    rw [step_eq,value,(limit_seq _ _).2];rfl
  have hu := (row_path n).line.last.1
  rw [append] at hu
  rw [Hit,he]
  apply begin_search (n := n)
  · have ht : evaluate (base n) ≤ term wT n := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact (base_lt _ (by omega)).le
    exact ht.trans_lt (by simpa using result_gt 0 n 0)
  · rw [cap_eval le_rfl le_rfl hu,Nat.sub_self]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,tower_rise (by decide : tailArg 0 0 < tailArg 0 1) _⟩))
  intro d hd he hs
  have h : d.pivot = cap n n 0 := by simpa [cap] using pivot hd he hs (lower le_rfl) (u := (0,0,0)) rfl
  have hh : d.pivot = (first n).1 := h
  rw [← hh]
  exact .here (by rw [compareTerm,h,cap_eval le_rfl (by decide) (first_std n),Nat.sub_self,if_pos rfl])

#print axioms run
#print axioms first_hit
end Ytosk.Inverse.Index.OmegaTower
