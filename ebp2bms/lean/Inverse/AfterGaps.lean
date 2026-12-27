import Inverse.AfterCut

/-! # Reduction to gaps between successive copies, proper extensions of the ridge and the sides -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Groups Markers
open Levels (stairs stairs_succ stairs_std plate)
open BMRank (rank)
variable {P M : Mat} {D : trio.State}

theorem High.stair_ready (h : High P) (k : Nat)
    (hd : D.1 = P ++ stairs (k+3)) (ih : Earlier D) : Snoc.Ready D.1 := by
  obtain ⟨he,hr⟩ := Levels.stairs_roots h (k+1)
  have ho := Levels.stairs_ot h (k+1)
  have hn : P ++ stairs (k+3) ≠ [] := by simp [h.base.seed.atomic.1]
  have hx := Levels.stairs_value h (k+1)
  have hb := Levels.stair_bounds h k
  have ha : isOT (Snoc.arg (P ++ stairs (k+3))) = true := by
    rw [he]; exact isOT_arg ho
  rw [← hx] at hr
  change Stack.Roots (P ++ stairs (k+3)) (evaluate (P ++ stairs (k+3))) at hr
  rw [← hd] at hr hn ha hb
  refine ⟨.node (fun n => evaluate (expand D.1 n)) D.2.1 D.2.2 hr
    (fun n _ => ih (trio.step D n) (.single ⟨hn,_,rfl⟩)) ?_ ?_,ha⟩
  · intro n _; rw [hd]; exact Levels.stair_desc h _ _
  intro t ht hl
  have hc : cof (evaluate D.1) = .omega := by
    rw [hd,hx]; exact Levels.stair_cof _ _
  obtain ⟨n,hn'⟩ := fs_cof_omega _ hb.1 hc _ ht hl
  obtain ⟨j,_,hj,_⟩ := hb.2 n
  exact ⟨j,hn'.le.trans hj⟩

/-- The least upper bound on the index locates an actual interval between adjacent matrices. -/
theorem locate (F : Nat → Mat) (h : ∀ i, Principal.standard (F i))
    (hl : TRIO.seqlex (F 0) D.1) (hu : ∃ i, ¬ TRIO.seqlex (F i) D.1) :
    ∃ i, TRIO.seqlex (F i) D.1 ∧
      (D.1 = F (i+1) ∨ TRIO.seqlex D.1 (F (i+1))) := by
  classical
  have hh := Nat.find_spec hu
  generalize he : Nat.find hu = j at hh
  cases j with
  | zero => exact (hh hl).elim
  | succ i =>
    refine ⟨i, not_not.mp (Nat.find_min hu (by omega : i < Nat.find hu)),?_⟩
    let A : trio.State := ⟨F (i+1),h _⟩
    exact ((Criterion.lex_le (A := D) (B := A) hh).eq_or_lt).imp
      (fun e => congrArg Subtype.val (Common.injective e)) Peel.lex.mp

def row (P : Mat) (k n : Nat) := expand (P ++ stairs (k+3)) (n+1)

theorem row_zero (P : Mat) (k : Nat) : row P k 0 = P ++ stairs (k+2) := by
  rw [row,expand_one,stairs_succ (k+2),← List.append_assoc,List.length_append (bs := [_]),
    List.length_singleton,Nat.add_sub_cancel,List.take_left]

theorem row_succ (P : Mat) (k n : Nat) :
    row P k (n+1) = row P k n ++ [(k+n+3,k+2,0)] := by
  simp [row,Levels.stair_expand,plate,Levels.copies,List.range_succ,List.append_assoc,
    lift_shift,TRIO.shiftr01]
  omega

theorem High.row_std (h : High P) (k n : Nat) : Principal.standard (row P k n) :=
  ⟨.exp _ (stairs_std h _).1,expand_ne_SRO (stairs_std h _).1 _⟩

theorem locate_row (h : High P) (k : Nat)
    (hl : TRIO.seqlex (P ++ stairs (k+2)) D.1)
    (hu : TRIO.seqlex D.1 (P ++ stairs (k+3))) :
    ∃ n, D.1 = row P k (n+1) ∨ Between D (row P k n) (k+n+3,k+2,0) := by
  let B : trio.State := ⟨_,stairs_std h (k+3)⟩
  have hn : B.1 ≠ [] := by simp [B,h.base.seed.atomic.1]
  have hb : rank D < rank B := Peel.lex.mpr hu
  rw [BMRank.eqn B hn,Ordinal.lt_iSup_iff] at hb
  obtain ⟨n,hx⟩ := hb
  have he : ¬ TRIO.seqlex (row P k n) D.1 := by
    intro he
    have hh := Peel.lex.mp (lt_of_le_of_lt (Order.lt_succ_iff.mp hx)
      (show rank (trio.step B n) < rank (trio.step B (n+1)) from by
        rw [Peel.lex]; change TRIO.seqlex (expand B.1 n) (expand B.1 (n+1))
        simp only [B,Levels.stair_expand,plate,Levels.copies,List.range_succ,List.flatMap_append,
          ← List.append_assoc]
        exact TRIO.seqlex_prefix (by simp [lift_shift,TRIO.shiftr01]) _))
    exact seqlex_irrefl _ (TRIO.seqlex_trans he hh)
  rw [← row_zero] at hl
  obtain ⟨i,hi,hi'⟩ := locate _ (h.row_std k) hl ⟨_,he⟩
  refine ⟨i,hi'.imp_right fun hv => ?_⟩
  have hs := h.row_std k (i+1)
  rw [row_succ] at hv hs
  exact ⟨hi,hv,hs⟩

def Interior (D : trio.State) (P : Mat) : Prop :=
  TRIO.seqlex (After.limit P) D.1 ∧ ∃ k n, 0 < k ∧
    (D.1 = row P k (n+1) ∨ Between D (row P k n) (k+n+3,k+2,0))

theorem High.refine_later (h : High P) (hc : Limit.Core D) (ih : Earlier D) (hl : Later D P) :
    Snoc.Ready D.1 ∨ Interior D P ∨ ∃ c Q, D.1 = Levels.next P ++ c::Q := by
  rcases hl with ⟨n,hn,hl,hu⟩|⟨Q,hq⟩
  · by_cases ha : TRIO.seqlex (After.limit P) D.1
    · have he : Levels.limit P = P ++ stairs 3 := by
        rw [Levels.limit,Woods.limit,Graft.diag,List.append_assoc,List.append_assoc]; rfl
      rw [he] at hl
      obtain ⟨i,hi,hi'⟩ := locate (fun j => P ++ stairs (j+3)) (fun j => stairs_std h _) hl
        ⟨n-3, by simpa [Nat.sub_add_cancel hn.le]⟩
      rcases hi' with hh|hh
      · exact .inl (h.stair_ready (i+1) hh ih)
      obtain ⟨j,hj⟩ := locate_row h (i+1) hi hh
      exact .inr (.inl ⟨ha,i+1,j,by omega,hj⟩)
    rw [Levels.limit,Woods.limit,Graft.diag,List.append_assoc,List.append_assoc] at hl
    exact .inl (After.range h D hc (TRIO.seqlex_trans (TRIO.seqlex_prefix (by simp : [(1,1,0),(2,2,0),(3,3,0)] ≠ []) P) hl) ha)
  cases Q with
  | nil => rw [List.append_nil] at hq; exact .inl (Ridge.ready h hq ih)
  | cons a Q => exact .inr (.inr ⟨a,Q,hq⟩)

theorem complete_of_interior
    (mid : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Interior D P → Snoc.Ready D.1)
    (ridge : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P →
      ∀ c Q, D.1 = Levels.next P ++ c::Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_later _ high
  intro D ih hc P h hl
  rcases h.refine_later hc ih hl with hh|hh|⟨c,Q,he⟩
  · exact hh
  · exact mid D ih hc P h hh
  exact ridge D ih hc P h c Q he

#print axioms High.stair_ready
#print axioms High.refine_later
#print axioms complete_of_interior
end Ytosk.Inverse.Gaps
