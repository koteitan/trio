import Inverse.IndexLine

/-! # Reverse prefix bound for the one-row expansion inside the index -/
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)

open TrioStd TrioCofPsi Term

/-- The converse direction of TrioCofPsi.add_lim with a uniform bracket.
The cases follow the decomposition in that proof. -/
theorem reverse_bound (N : Nat) : ∀ α : Term, AllNil α → ZT α → α ≠ nil → lastOne α = false →
    ∀ (rp1 lastX : Nat) (pz : Bool) (j : Nat), (pz = true → AllOne α) →
    ∀ P : List (List Nat), (∀ c ∈ P, c.length = 3) →
      P ++ addUnits rp1 lastX pz (j + 1) (exT N α)
        <+: expandRL 3 (N+1) (P ++ addUnits rp1 lastX pz (j + 1) α) := by
  intro α
  induction α with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a X Y _ _ ihY =>
    intro hA hZ _ hl rp1 lastX pz j hpz P hP
    by_cases hY : Y = nil
    · subst hY
      have hX : X ≠ nil := by
        intro h; subst h; simp [lastOne] at hl
      have hpzf : pz = false := by
        cases pz with
        | false => rfl
        | true => exact absurd (hpz rfl).1 hX
      subst hpzf
      rw [addUnits_last _ _ _ _ _ _ hX]
      by_cases h1 : lastOne X = true
      · by_cases h0 : dropLastT X = nil
        · rw [exT_last N a X hX, if_pos h1, h0, addUnits_ones, peelOne_of_dropLast_nil h1 h0,
            show mulUnits (rp1 + 1) (j + 1) nil = [] from rfl, expandRL_anchor_root]
        · apply List.IsPrefix.trans _ (expandRL_prefix_succ 3 N _)
          have hE := expandRL_digit_unit N rp1 j P (mulUnits (rp1 + 1) (j + 1)
            (peelOne (dropLastT X))) (mulUnits_tail rp1 j _)
          rw [mulUnits_peel_snoc _ _ h1 h0,
            show [rp1, j, 0] :: [rp1 + 1, j + 1, 1] :: (mulUnits (rp1 + 1) (j + 1)
              (peelOne (dropLastT X)) ++ [[rp1 + 1 + 1, j + 1, 1]])
              = ([rp1, j, 0] :: [rp1 + 1, j + 1, 1] :: mulUnits (rp1 + 1) (j + 1)
                (peelOne (dropLastT X))) ++ [[rp1 + 2, j + 1, 1]] by simp, hE,
            exT_last N a X hX, if_pos h1, addUnits_repT _ h0]
          refine prefix_append_left P (prefix_of_eq ?_)
          congr 1
          refine List.map_congr_left (fun c _ => ?_)
          rw [bodyU, List.map_cons, mulUnits_asc c _ _ (by omega)]
          simp [ascCol]
      · have h1' : lastOne X = false := by simpa using h1
        apply List.IsPrefix.trans _ (expandRL_prefix_succ 3 N _)
        have hP' : ∀ c ∈ P ++ [[rp1, j, 0], [rp1 + 1, j + 1, 1]], c.length = 3 :=
          TrioCofPsi.wf_append hP (by intro c hc; simp at hc; rcases hc with rfl | rfl <;> rfl)
        have e1 := mul_exact N (rp1 + 1) (j + 1) X hA.2.1 hX h1' _ hP'
        rw [exT_last N a X hX, if_neg h1, addUnits_last _ _ _ _ _ _
          (exT_ne_nil N hX h1'), peelOne_of_not_lastOne hX h1']
        obtain ⟨S,hS⟩ := mulUnits_prefix (rp1+1) (j+1) (exT N X)
        refine ⟨S,?_⟩
        simpa [hS] using e1.symm
    · have hYb : (Y == nil) = false := by simpa using hY
      have hlY : lastOne Y = false := by
        simpa only [lastOne, hYb, Bool.false_eq_true, if_false] using hl
      obtain ⟨U, r', l', hU⟩ := addUnits_cons_split rp1 lastX pz (j + 1) a X
      have hwU : ∀ c ∈ U, c.length = 3 := by
        have := WF3_addUnits (cons a X nil) rp1 lastX pz (j + 1)
        rw [hU, show addUnits r' l' (X == nil) (j + 1 + 1) nil = [] from rfl,
          List.append_nil] at this
        exact wf_of_WF3 this
      have hN' := ihY hA.2.2 hZ.2 hY hlY r' l' (X == nil) (j + 1)
        (fun h => hZ.1 (by simpa using h)) (P ++ U) (TrioCofPsi.wf_append hP hwU)
      rw [exT]
      simp only [hYb, Bool.false_eq_true, if_false]
      rw [hU, hU, ← List.append_assoc, ← List.append_assoc]
      exact hN'


theorem reverse_step (hd : dom X.1 = Term.tw) (n : Nat) :
    matrix (exbE0.step X n) <+: expand (matrix X) (n+2) := by
  have h := allNil_of_state X
  obtain ⟨hne,hl⟩ := lim_of_dom _ h hd
  have he := reverse_bound n X.1 h (zeros h X.2.1) hne hl 0 0 false 0
    (by simp) [] (by simp)
  rw [exT_eq_step] at he
  rw [mapped,matrix]
  exact he.map _

#print axioms reverse_step
end Ytosk.Inverse.Index
