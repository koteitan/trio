import Inverse.VaultTail

/-! # Intervals starting at interior prefixes -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Peak

structure Safe (P : Mat) : Prop where
  std : standard (P ++ tailM)
  large : Inlay.arg ≤ Snoc.arg P
  high : Limit.High (Snoc.arg P)
  base : isOT (psi z (Snoc.arg P) z) = true
  top : isOT (result (Snoc.arg P) (Om one)) = true

def safe (P : Mat) : Bool :=
  Locate.accepts (P ++ tailM) && decide (Inlay.arg ≤ Snoc.arg P) &&
  (summands (Snoc.arg P)).all (fun q => decide (Om one ≤ q)) &&
  isOT (psi z (Snoc.arg P) z) && isOT (result (Snoc.arg P) (Om one))

theorem safe_iff : safe P = true ↔ Safe P := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Locate.accepts_iff]
  exact ⟨fun ⟨⟨⟨⟨hs,hb⟩,hl⟩,ho⟩,ht⟩ => ⟨hs,hb,hl,ho,ht⟩,
    fun h => ⟨⟨⟨⟨h.std,h.large⟩,h.high⟩,h.base⟩,h.top⟩⟩

theorem Safe.prefix_std (h : Safe P) : standard P := by
  simpa using Sibling.take (i:=P.length) h.std

theorem Safe.value (h : Safe P) (ha : Atomic P) :
    evaluate (P ++ tailM) = result (Snoc.arg P) (Om one) := by
  have hr := (Row.panel_pre (edge.row.pre 1)).read (March.empty 1)
    (by rw [app_z_right];exact isOT_app_right (isOT_arg h.top))
  rw [List.append_nil,app_z_right] at hr
  exact read hr.simple ha h.prefix_std rfl (by decide : tailM ≠ []) h.std h.top

theorem Safe.exact (h : Safe P) (ha : Atomic P) (i n : Nat) :
    evaluate (expand (P ++ tailM) i) = fs (evaluate (P ++ tailM)) (natT n) ↔ i = n+1 := by
  rw [h.value ha];exact exact_indices ha h.prefix_std rfl h.std h.top i n

theorem Safe.witness (h : Safe P) (ha : Atomic P) (n : Nat) :
    Peak.witness (P ++ tailM) n (n+2) = true := by
  simp only [Peak.witness,Bool.and_eq_true,decide_eq_true_eq]
  rw [(h.exact ha _ (n+1)).mpr rfl,h.value ha]
  exact ⟨⟨⟨h.top,le_rfl⟩,(Nested.increasing (term_seq _ 0).1 (Nat.lt_succ_self n)).le⟩,
    (Normal.omega_ot h.top (term_seq _ 0).1 _).2⟩

theorem Safe.close (h : Safe P) (ha : Atomic P) (ht : Certified P) :
    After.Closed P (P ++ tailM) (Inlay.Sub.initial.arg (Snoc.arg P) arg) := by
  unfold Certified at ht
  rw [Weak.eval_atomic ha h.prefix_std.1 h.prefix_std.2,← sp_eq_spArg,
    sp_fold (Snoc.arg P) z h.base] at ht
  exact edge.row.outer ⟨⟨ha,ht,isOT_arg h.base,h.high⟩,rfl⟩ h.large h.std h.top

theorem interior (ha : Atomic D.1) (ih : Earlier D) (hp : 0 < i) (hi : i < D.1.length)
    (h : Safe (D.1.take i)) (hl : ¬ TRIO.seqlex tailM (D.1.drop i)) : Correct D := by
  let P := D.1.take i
  let B : trio.State := ⟨P,h.prefix_std⟩
  have hat : Atomic P := by
    refine ⟨List.length_pos_iff.mp (by simp [P,hp,hi.le]),fun j hj hj' => ?_⟩
    simp only [P,List.length_take,lt_min_iff] at hj'
    rw [show P = D.1.take i from rfl,entry_take _ _ hj'.1]
    exact ha.2 _ hj hj'.2
  have hn : D.1.drop i ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop];omega)
  have he : P ++ D.1.drop i = D.1 := List.take_append_drop _ _
  have hb : TRIO.seqlex B.1 D.1 := he ▸ TRIO.seqlex_prefix hn P
  have ht := (h.close hat (ih B (BMRank.rank_lt_iff.mp (Peel.lex.mpr hb)))).seed.tree
  let C : trio.State := ⟨P ++ tailM,h.std⟩
  have hu : rank D ≤ rank C := by
    apply Criterion.lex_le
    change ¬ TRIO.seqlex (P ++ tailM) D.1
    rwa [← show P ++ D.1.drop i = D.1 from he,TRIO.seqlex_append_cancel]
  apply BMRank.of_tree
  rcases hu.eq_or_lt with he|he
  · rw [Common.injective he];exact ht.path C rfl .refl
  exact ht.path C rfl (BMRank.rank_lt_iff.mp he).to_reflTransGen

theorem safe_marker (k : Nat) : safe (A k).1 = true := by
  apply safe_iff.mpr
  refine ⟨standard_at k,?_,?_,?_,?_⟩ <;> rw [Gaps.first_arg k]
  · exact (larger k).le
  · exact large k z
  · exact Markers.top_ot k
  · exact edge.valid k

def guarded (M : Mat) :=
  (List.range M.length).all fun i => i == 0 || !safe (M.take i) || Search.lex tailM (M.drop i)

theorem guarded_or_done (ha : Atomic D.1) (ih : Earlier D) :
    guarded D.1 = true ∨ Correct D := by
  by_cases hc : Correct D
  · exact .inr hc
  left
  simp only [guarded,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Search.lex_iff]
  intro i hi
  by_cases hz : i = 0
  · exact .inl (.inl hz)
  cases hs : safe (D.1.take i) with
  | false => exact .inl (.inr rfl)
  | true =>
    right
    by_contra hl
    exact hc (interior ha ih (Nat.pos_of_ne_zero hz) hi (safe_iff.mp hs) hl)

#print axioms guarded_or_done
#print axioms interior
#print axioms Safe.witness
end Peak
end Ytosk.Inverse.Vault.Replay

