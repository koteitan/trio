import Inverse.OmegaIndices

/-! # Bounds through ytosk normalization at successive omega towers -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)

inductive Mode
  | row
  | tag

variable {u : Mode}

def gate (u : Mode) (m : Nat) :=
  match u with
  | .row => tower wT (Om one) m
  | .tag => tower wT z (max 1 m)

def point (u : Mode) (m : Nat) := psi z (gate u m) z

theorem gate_eq (u : Mode) (m : Nat) :
    gate u (m+1) = psi wT (tower wT (match u with | .row => Om one | .tag => z) m) z := by
  cases u with
  | row => rfl
  | tag => rw [gate,max_eq_right (by omega)];rfl

theorem gate_zero (u : Mode) : gate u 0 = Om (match u with | .row => one | .tag => wT) := by
  cases u <;> rfl

theorem gate_succ (m : Nat) (h : u = .tag → m ≠ 0) :
    gate u (m+1) = psi wT (gate u m) z := by
  rw [gate_eq]
  cases u with
  | row => rfl
  | tag => rw [gate,max_eq_right (Nat.pos_of_ne_zero (h rfl))]

theorem positive (m : Nat) : z < gate u m := by
  cases m with
  | zero => rw [gate_zero];exact z_lt_psi _ _ _
  | succ => rw [gate_eq];exact z_lt_psi _ _ _

theorem grow (u : Mode) : Monotone (gate u) := by
  apply monotone_nat_of_le_succ
  intro m
  cases u with
  | row =>
    induction m with
    | zero => decide
    | succ m ih =>
      rw [gate_succ (m+1) (by simp),gate_succ m (by simp)]
      rcases ih.eq_or_lt with h|h
      · exact le_of_eq (congrArg (fun t => psi wT t z) h)
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h⟩)).le
  | tag =>
    have ht : StrictMono (tower wT z) := strictMono_nat_of_lt_succ (tower_lt wT)
    exact ht.monotone (by omega : max 1 m ≤ max 1 (m+1))

theorem gate_max (m : Nat) : gate u m < Om (add wT one) := by
  cases m with
  | zero => cases u <;> decide
  | succ => rw [gate_eq];exact psi_lt_psi_z_iff.mpr (.inl (by decide : wT < add wT one))

theorem head_lt (h : head x < gate u m) : x < gate u m := by
  cases m with
  | zero => rw [gate_zero] at h ⊢;exact lt_of_head_lt h
  | succ => rw [gate_eq] at h ⊢;exact lt_of_head_lt h

theorem plus_lt (hx : x < gate u m) (hy : y < gate u m) : add x y < gate u m := by
  apply head_lt
  rcases head_add_or x y with he|he <;> rw [he]
  · exact (head_le_self x).trans_lt hx
  exact (head_le_self y).trans_lt hy

theorem sum_lt {l : List T} (h : ∀ x ∈ l, Form x ∧ x < gate u m) : sumN l < gate u m := by
  induction l using List.reverseRecOn with
  | nil => exact positive _
  | append_singleton l x ih =>
    obtain ⟨hf,hx⟩ := h x (by simp)
    rw [sumN_snoc,((sum_form l).plus hf).fixed]
    exact plus_lt (ih fun t ht => h _ (by simp [ht])) hx

/-- All arguments and all summands, including those that may be exposed
by spArg when the subscript goes down. -/
def Below (u : Mode) (m : Nat) : T → Prop
  | z => True
  | psi a b c => psi a b z < gate u m ∧ Below u m b ∧ Below u m c

theorem Below.lt (h : Below u m x) : x < gate u m := by
  cases x with
  | z => exact positive _
  | psi => exact head_lt h.1

theorem Below.plus (hx : Below u m x) (hy : Below u m y) : Below u m (add x y) := by
  induction x with
  | z => exact hy
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Below] at hx
      rw [add];split
      · exact hy
      exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Below.sum {l : List T} (h : ∀ x ∈ l, Form x ∧ Below u m x) : Below u m (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l x ih =>
    obtain ⟨hf,hx⟩ := h x (by simp)
    rw [sumN_snoc,((sum_form l).plus hf).fixed]
    exact (ih fun t ht => h _ (by simp [ht])).plus hx

theorem Below.cut (hx : Below u m x) : Below u m (Ytosk.cut y x) := by
  induction x with
  | z => trivial
  | psi a b c _ _ ih =>
    rw [Below] at hx
    rw [Ytosk.cut];split
    · trivial
    exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Below.no_cut (hx : Below u m x) : Ytosk.cut (add wT one) x = z := by
  induction x with
  | z => rfl
  | psi a b c _ _ ih =>
    rw [Below] at hx
    rw [Ytosk.cut,ih hx.2.2]
    exact if_pos ⟨rfl,hx.1.trans (gate_max _)⟩

theorem Below.replace (hx : Below u m (psi s y c)) : Below u m (H s y) := by
  rw [Below] at hx
  rw [H]
  refine hx.2.1.cut.plus ?_
  rw [sub];split
  · exact ⟨hx.1,hx.2.1,trivial⟩
  · trivial

theorem Below.fold (hb : Below u m b) (hx : Below u m x) : Below u m (spArg a b x) := by
  induction x generalizing b with
  | z => exact hb
  | psi s y c _ _ ih =>
    rw [spArg_cons]
    apply ih _ hx.2.2
    rw [Ytosk.step];split
    · exact hx.replace
    exact hb.plus ⟨hx.1,hx.2.1,trivial⟩

theorem upper_fold (hf : Form x) (hx : Below u m x) (hu : x < gate u k) (hb : b < gate u k) :
    spArg wT b x < gate u k := by
  induction x generalizing b with
  | z => exact hb
  | psi s y c _ _ ih =>
    obtain ⟨_,_,hc,hle,_⟩ := cons_iff.mp hf
    have hh : psi s y z < gate u k := (head_le_self _).trans_lt hu
    rw [spArg_cons]
    apply ih hc hx.2.2 (head_lt (hle.trans_lt hh))
    rw [Ytosk.step]
    split
    · rename_i hg
      have hs : s = wT := by
        have he : Om wT < psi s y c := hg.2
        have h1 : wT ≤ s := le_of_not_gt (fun h => he.not_ge (psi_lt_psi.mpr (.inl h)).le)
        have h2 : s < add wT one := (psi_lt_psi_z_iff.mp
          (hx.1.trans (gate_max m))).resolve_right (fun h => not_lt_z _ h.2)
        rw [add_one_eq_app,← succ] at h2
        exact le_antisymm (lt_succ_iff.mp h2) h1
      subst s
      rw [H,hx.2.1.no_cut,sub]
      split
      · exact hh
      exact positive _
    exact plus_lt hb hh

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.upper_fold
