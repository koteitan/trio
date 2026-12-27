import Inverse.SuccDuplicate

/-! # The inverse candidate at every successor of a nonzero limit -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)
open Groups Layers
open Third (offset span)
variable {L K : List (Mat × T)}

open TrioSucc (sZ sR sI)

theorem repeated (hd : Placed 0 L) (hk : Placed 0 K) (a : T) (j n m : Nat) :
    Twin (block j L ++ tipped (j*2+2) (j+1) n (m+1) ++ tailBlock j K) j a
      (succ (add a (unit L))) (tower (succ (add a (unit L))) (endValue (add a (unit L)) (add a (unit K)) n m) n) := by
  refine ⟨by simp [part_eq,tailBlock],by rw [part_eq];rfl,⟨1,by rw [part_eq];rfl⟩,
    ?_,(unit_gt hd a).trans (lt_succ_self _),?_⟩
  · intro i hi hi'
    by_cases hv : i < (block j L ++ tipped (j*2+2) (j+1) n (m+1)).length
    · rw [← entry_take _ _ hv,List.take_left]
      by_cases he : i < (block j L).length
      · rw [← entry_take _ _ he,List.take_left];exact (alone hd j a).later hi he
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [List.length_append] at hv
      rw [Blocks.ent_right,tipped_depth (Nat.lt_of_add_lt_add_left hv)];omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hv)
    rw [Blocks.ent_right]
    simp only [List.length_append,tailBlock,List.length_cons] at hi'
    cases k with
    | zero => exact Nat.lt_succ_self _
    | succ k => exact Nat.lt_of_succ_lt (band_min (by omega : k < (band (j*2+2) (j+1) K).length))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc,← List.append_assoc] at he
  obtain ⟨r,t,hu⟩ := make_duplicate he hd.1 hk.1 hc
  exact hu.value hc hv ha hd hk rfl rfl hg

theorem full_tag (h : Frame M j a s d r Q) (n m : Nat) :
    Twin (M ++ tipped d r n (m+1) ++ Q) j a (succ s) (tower (succ s) (original s n m) n) := by
  induction h with
  | last j a hd => exact repeated hd hd a j n m
  | cons hd _ ih => simpa only [List.append_assoc] using ih.cons hd

theorem part_tag (h : Frame M j a s d r Q) (ha : isOT a = true)
    (hi : 0 < i) (hl : i < Q.length) (n m : Nat) :
    ∃ x, isOT x = true ∧ x < s ∧ Twin (M ++ tipped d r n (m+1) ++ Q.take i) j a
      (succ s) (tower (succ s) (endValue s x n m) n) := by
  induction h with
  | last j a hd =>
    obtain ⟨K,he,hk,hh⟩ := tail_part hd hi hl
    rw [he]
    exact ⟨_,isOT_add ha (single hk).1,Ytosk.add_lt_add_left _ hh,repeated hd hk a j n m⟩
  | cons hd _ ih =>
    obtain ⟨x,ho,hx,hh⟩ := ih (isOT_add ha (single hd).1) hl
    exact ⟨_,ho,hx,by simpa only [List.append_assoc] using hh.cons hd⟩

theorem flag (h : ¬ Simple X) : X.1 ≠ .nil ∧ sZ X.1 = false := by
  have hn : X.1 ≠ .nil := fun he => h (.inl he)
  refine ⟨hn,?_⟩
  cases he : sZ X.1 with
  | false => rfl
  | true =>
    obtain ⟨⟨_,u,_,hu,_⟩,_⟩ := final_units (allNil_of_state X) X.2.1 hn 0 0 z rfl he
    rw [add_z_left] at hu
    exact (h (simple_of_plain X (.inr ⟨_,hu⟩))).elim

theorem limit_output (h : ¬ Simple X) (n : Nat) :
    (output X n).1 = matrix X ++ cell (sR X.1) (sI X.1-1) n := by
  obtain ⟨hn,hz⟩ := flag X h
  obtain ⟨P,d,r,hm,_⟩ := route X
  have hp := hm 0
  have he : (output X 0).1 = matrix (next X) := by
    rw [output,Extension.out_zero]
    exact Extension.agrees _ (base_gt X)
  rw [he,matrix,show (next X).1 = X.1.addT Term.t1 from rfl,TrioSucc.omegaIndexMatrix_succ,
    if_neg (by simp [hz]),ofL,List.map_append] at hp
  change matrix X ++ [(sR X.1,sI X.1-1,0),(sR X.1+1,sI X.1,0)] =
    P ++ [(d,r,0),(d+1,r+1,0)] at hp
  have ht : (matrix X).length = P.length := by
    have hh := congrArg List.length hp;simp at hh;exact hh
  have hu := congrArg (List.take P.length) hp
  have hP : P = matrix X := by
    rw [List.take_left] at hu
    rw [← ht,List.take_left] at hu
    exact hu.symm
  subst P
  have hv := List.append_cancel_left hp
  simp only [List.cons.injEq,Prod.mk.injEq] at hv
  rw [hm,hv.1.1,hv.1.2.1]

theorem limit_tip (h : ¬ Simple X) (n j : Nat) :
    (tip X n j).1 = matrix X ++ tipped (sR X.1) (sI X.1-1) n (j+1) :=
  tip_eq _ (limit_output X h) _ _

def tagged (X : exbE0.State) (n j : Nat) := (tip X n j).1 ++ replayTag X

theorem tagged_roots (h : ¬ Simple X) (n j : Nat) (hs : Std (tagged X n j)) :
    Stack.Roots (tagged X n j) (readTerm (exbOT.step (source X n) j).1) := by
  obtain ⟨hn,hz⟩ := flag X h
  rw [tagged,limit_tip X h] at hs ⊢
  rw [actual]
  have ht := full_tag (frame X hn hz) n j
  have ho := (read_ot _).mpr (exbOT.step (source X n) j).2.1
  rw [actual] at ho
  apply ht.roots hs
  refine ⟨ho,?_⟩
  cases n with
  | zero => cases j with
    | zero => exact z_lt_psi _ _ _
    | succ j => rw [tower,next_original];exact z_lt_psi _ _ _
  | succ n => exact z_lt_psi _ _ _


theorem tagged_short (h : ¬ Simple X) (n j : Nat) (hi : 0 < i) (hl : i < (replayTag X).length)
    (hs : Principal.standard ((tip X n j).1 ++ (replayTag X).take i)) :
    evaluate ((tip X n j).1 ++ (replayTag X).take i) < readTerm (exbOT.step (source X n) j).1 := by
  obtain ⟨hn,hz⟩ := flag X h
  obtain ⟨x,ho,hx,ht⟩ := part_tag (frame X hn hz) rfl hi hl n j
  have hr : Rest x (readTerm X.1) := by
    refine ⟨ho,hx.le,?_⟩
    intro he
    have hh : succ (init (readTerm X.1)) = readTerm X.1 := by
      rw [succ,← show last (readTerm X.1) = one from beq_iff_eq.mp he]
      exact init_app_last _
    exact (h (simple_of_plain X (.inr ⟨_,hh.symm⟩))).elim
  have hp : Partial (readTerm X.1) n (endValue (readTerm X.1) x n j) := by
    refine ⟨?_,_,j,tip_seed X hr n,rfl⟩
    cases j with
    | zero => exact z_lt_psi _ _ _
    | succ j => rw [end_step];exact z_lt_psi _ _ _
  rw [limit_tip X h] at hs ⊢
  rw [(ht.roots hs.1 (partial_gap X hp)).value hs.1 hs.2,actual]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (end_lt hx n j) (n+1)⟩)

#print axioms tagged_roots
#print axioms tagged_short
end Ytosk.Inverse.Index.SuccTower
