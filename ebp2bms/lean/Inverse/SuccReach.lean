import Inverse.SuccLimit

/-! # Standardness and position of the tagged fundamental-sequence term -/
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

open Principal (standard)
open TrioSucc (sZ sR sI)

def Strip (N : Mat) (d : Nat) :=
  ∀ i < N.length, ∃ r, col N i = (d+i,r,0)

theorem strip_train (d r n j : Nat) : Strip (train d r n j) d := by
  induction j generalizing d with
  | zero => intro i hi;contradiction
  | succ j ih =>
    intro i hi
    rw [train_next] at hi ⊢
    by_cases hl : i < (cell d r n).length
    · rw [← col_take _ hl,List.take_left]
      cases i with
      | zero => exact ⟨_,rfl⟩
      | succ i =>
        rw [cell_len] at hl
        refine ⟨r+1,?_⟩
        rw [cell,show i+1 = [(d,r,0)].length+i by simp;omega,Blocks.col_right,rail_col (by omega)]
        simp;omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [List.length_append] at hi
    rw [Blocks.col_right,cell_len,← Nat.add_assoc d (n+2) i]
    exact ih _ _ (Nat.lt_of_add_lt_add_left hi)

theorem strip_tip (d r n j : Nat) : Strip (tipped d r n j) d := by
  intro i hi
  rw [tipped] at hi ⊢
  by_cases hl : i < (train d r n j).length
  · rw [← col_take _ hl,List.take_left];exact strip_train _ _ _ _ _ hl
  rw [show i = (train d r n j).length+0 by rw [List.length_append,List.length_singleton] at hi;omega,
    Blocks.col_right,train_len]
  exact ⟨r,rfl⟩

open Sibling in
theorem lower_depth (h : Strip N d) (hi : i < N.length) (hc : col N i = (d+i,r,0))
    (hs : Principal.standard (P ++ N ++ [(d+i+1,0,0)])) :
    Copy (P ++ N ++ [(d+i+1,0,0)]) (P ++ N) (P.length+i) 0 0 ∧
    col (P ++ N ++ [(d+i+1,0,0)]) (P.length+i) = (d+i,r,0) ∧
    Principal.standard (P ++ N ++ [(d+i,r,0)]) := by
  let M := P ++ N
  let A := M ++ [(d+i+1,0,0)]
  have hl : M.length = P.length+N.length := by simp [M]
  have hv : col A M.length = (d+i+1,0,0) := Blocks.col_right _ [(d+i+1,0,0)] 0
  have hh (k : Nat) (hk : k < N.length) : col A (P.length+k) = col N k := by
    rw [← col_take _ (by omega : P.length+k < M.length),show A.take M.length = M from List.take_left,
        show M = P ++ N from rfl,Blocks.col_right]
  have hp : par A 0 M.length = some (P.length+i) := by
    rw [par0_spec,e0_of_col hv,e0_of_col ((hh i hi).trans hc)]
    refine ⟨by omega,by omega,?_⟩
    intro k hk hk'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : P.length ≤ k)
    obtain ⟨_,he⟩ := h k (by omega)
    rw [e0_of_col ((hh k (by omega)).trans he)];omega
  have he : Copy A M (P.length+i) 0 0 := Sibling.copy (Sibling.row _ _) hp (by simp) rfl rfl
  exact ⟨he,(hh i hi).trans hc,(he.first hs ((hh i hi).trans hc)).2⟩

theorem lower_all (h : Strip N d) (hd : 0 < d)
    (hs : Principal.standard (P ++ N ++ [(d+N.length,r,0)])) :
    Principal.standard (P ++ N ++ [(d,0,0)]) := by
  suffices ∀ i ≤ N.length, Principal.standard (P ++ N ++ [(d+i,0,0)]) from this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact Levels.lower_index_all (by omega) hs (Nat.zero_le _)
  | of_succ i hi ih =>
    obtain ⟨r,hr⟩ := h _ hi
    exact Levels.lower_index_all (by omega) (lower_depth h hi hr ih).2.2 (Nat.zero_le _)

theorem tagged_prefix (h : ¬ Simple X) (n j : Nat) :
    ∃ Q, rawStep X n (j+1) = (tip X n j).1 ++
      (sR X.1+(tipped (sR X.1) (sI X.1-1) n (j+1)).length,sI X.1-1+1,0)::Q := by
  rw [raw_eq,limit_output X h,expand_cell,last_copy,limit_tip X h,tipped,
    List.length_append,train_len,List.length_singleton,cell,rail_head]
  simp only [List.append_assoc,List.cons_append,List.nil_append,← Nat.add_assoc]
  exact ⟨_,rfl⟩


theorem tagged_standard (h : ¬ Simple X) (n j : Nat) : Principal.standard (tagged X n j) := by
  obtain ⟨hn,hz⟩ := flag X h
  obtain ⟨A,r,ha,hd,hr,ht,h₀,hh⟩ := (frame X hn hz).end_col
  obtain ⟨Q,he⟩ := tagged_prefix X h n j
  have hs := raw_standard X n (j+1)
  rw [he,limit_tip X h] at hs
  let U := tipped (sR X.1) (sI X.1-1) n (j+1)
  have hv : Principal.standard (matrix X ++ U ++ [(sR X.1+U.length,sI X.1-1+1,0)]) := by
    change Principal.standard (matrix X ++ U ++ ([(sR X.1+U.length,sI X.1-1+1,0)] ++ Q)) at hs
    rw [← List.append_assoc] at hs
    have hu := Sibling.take (i := (matrix X ++ U ++ [(sR X.1+U.length,sI X.1-1+1,0)]).length) hs
    rw [List.take_left] at hu;exact hu
  have hs' := lower_all (strip_tip _ _ _ _) (by omega) hv
  have hh' := twice (A := A) (M := replayTag X ++ U)
    (by rw [← col_take _ ht,List.take_left,h₀] : col (replayTag X ++ U) 0 = (r,sI X.1-1,1))
    (by simp;omega) (by
      intro i hi hi'
      by_cases he : i < (replayTag X).length
      · rw [← entry_take _ _ he,List.take_left];exact hh _ hi he
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
      rw [List.length_append] at hi'
      rw [Blocks.ent_right,tipped_depth (Nat.lt_of_add_lt_add_left hi')];omega)
  change Principal.standard (matrix X ++ U ++ [(sR X.1,0,0)]) at hs'
  rw [ha,hd,List.append_assoc A] at hs'
  have hg : Principal.standard (A ++ (replayTag X ++ U) ++ (replayTag X ++ U)) :=
    hh' ▸ (show Principal.standard (expand _ 2) from ⟨.exp 2 hs'.1,expand_ne_SRO hs'.1 _⟩)
  rw [← List.append_assoc,← List.append_assoc A,← ha] at hg
  rw [tagged,limit_tip X h]
  simpa only [List.take_left] using Sibling.take (i := (matrix X ++ U ++ replayTag X).length) hg


open BMRank (rank)
open Relation

theorem tagged_between (h : ¬ Simple X) (n j : Nat) :
    TRIO.seqlex (tip X n j).1 (tagged X n j) ∧
    TRIO.seqlex (tagged X n j) (rawStep X n (j+1)) := by
  obtain ⟨hn,hz⟩ := flag X h
  obtain ⟨_,r,_,hd,_,ht,h₀,_⟩ := (frame X hn hz).end_col
  obtain ⟨Q,he⟩ := tagged_prefix X h n j
  rw [tagged,he]
  refine ⟨TRIO.seqlex_prefix (List.length_pos_iff.mp ht) _,?_⟩
  rw [TRIO.seqlex_append_cancel]
  cases hx : replayTag X with
  | nil => rw [hx] at ht;contradiction
  | cons c L =>
    rw [hx] at h₀
    change c = _ at h₀
    rw [h₀];left;unfold TRIO.collt;left;omega

instance simpleDecidable (X : exbE0.State) : Decidable (Simple X) := by
  unfold Simple;infer_instance

def child (X : exbE0.State) (n j : Nat) : trio.State :=
  if h : Simple X then tip X n j else ⟨tagged X n j,tagged_standard X h n j⟩

theorem child_val (n j : Nat) :
    Val (child X n j).1 (readTerm (exbOT.step (source X n) j).1) := by
  rw [child]
  split
  · exact (tip_iff X _ _).mpr ‹_›
  rename_i h
  have hs := tagged_standard X h n j
  have hv := (tagged_roots X h n j hs.1).value hs.1 hs.2
  exact hv ▸ evaluate_val hs.1 hs.2

theorem middle (n j : Nat) :
    rank (copy X n j) < rank (child X n j) ∧ rank (child X n j) < rank (copy X n (j+1)) := by
  rw [child]
  split
  · exact tip_middle X _ _
  rename_i h
  obtain ⟨hl,hh⟩ := tagged_between X h n j
  refine ⟨(tip_middle X n j).1.trans (Peel.lex.mpr hl),Peel.lex.mpr ?_⟩
  rw [copy_eq];exact hh

theorem child_between (n j : Nat) :
    TransGen (bmsAllL 2).Rel ((bmsAllL 2).step (embed (output X (n+1))) j) (embed (child X n j)) ∧
    TransGen (bmsAllL 2).Rel (embed (child X n j)) ((bmsAllL 2).step (embed (output X (n+1))) (j+1)) := by
  have he (i : Nat) : embed (copy X n i) = (bmsAllL 2).step (embed (output X (n+1))) i :=
    expand_bridge (output _ _).2.1 _
  rw [← he,← he,Extension.raw_reach,Extension.raw_reach]
  exact middle _ _ _

theorem child_step (n j : Nat) :
    TransGen (bmsAllL 2).Rel (embed (child X n j)) (embed (output X (n+1))) := by
  apply Extension.raw_reach.mpr
  exact (middle X n j).2.trans (BMRank.decrease ⟨output_nonempty X _,_,rfl⟩)

theorem child_cofinal (n : Nat) (C : (bmsAllL 2).State)
    (hr : (bmsAllL 2).Rel C (embed (output X (n+1)))) :
    ∃ j, TransGen (bmsAllL 2).Rel C (embed (child X n j)) := by
  obtain ⟨_,j,rfl⟩ := hr
  exact ⟨j,(child_between X n j).1⟩

#print axioms tagged_standard
#print axioms child_val
#print axioms child_between
#print axioms child_step
#print axioms child_cofinal
end Ytosk.Inverse.Index.SuccTower
