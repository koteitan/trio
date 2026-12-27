import Inverse.Principal

/-! # A condition on the outer summands preserved by normalization
The test on arguments does not inspect components inside the subscripts.
It suffices to prove that normalizing twice gives the same result.
-/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}


def Flat (a b : T) : Prop := ∀ {s y}, psi s y z ∈ summands b → ¬ s < a → y < b

inductive Form : T → Prop
  | zero : Form z
  | cons {a b c : T} : Form a → Form b → Form c → head c ≤ psi a b z → Flat a b → Form (psi a b c)

theorem cons_iff : Form (psi a b c) ↔ Form a ∧ Form b ∧ Form c ∧ head c ≤ psi a b z ∧ Flat a b := by
  constructor
  · intro h;cases h with | cons u v w i j => exact ⟨u,v,w,i,j⟩
  rintro ⟨u,v,w,h,k⟩
  exact .cons u v w h k

theorem Form.of_ot (h : isOT x = true) : Form x := by
  induction x with
  | z => exact .zero
  | psi a b c ia ib ic =>
    exact .cons (ia (isOT_sub h)) (ib (isOT_arg h)) (ic (isOT_rest h))
      (isOT_psi_iff.mp h).2.2.2.1 (fun ht hs => comps_lt h _ (comps_of_summand ht hs))

theorem Form.left (h : Form (app p x)) : Form p := by
  induction p with
  | z => exact .zero
  | psi a b c _ _ ih =>
    rw [app_psi,cons_iff] at h
    refine .cons h.1 h.2.1 (ih h.2.2.1) ?_ h.2.2.2.2
    cases c with
    | z => exact z_le _
    | psi => exact h.2.2.2.1

theorem Form.right (h : Form (app p x)) : Form x := by
  induction p with
  | z => exact h
  | psi a b c _ _ ih => exact ih (cons_iff.mp h).2.2.1

theorem Form.append (hp : Form p) (hx : Form x)
    (h : ∀ q ∈ summands p, head x ≤ q) : Form (app p x) := by
  induction hp with
  | zero => exact hx
  | @cons a b c ha hb hc hl hf _ _ ih =>
    refine .cons ha hb (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))) ?_ hf
    cases c with
    | z => exact h _ List.mem_cons_self
    | psi => exact hl

theorem Form.bound (h : Form (app p x)) (hp : p ≠ z) : head x ≤ head p := by
  induction p with
  | z => contradiction
  | psi a b c _ _ ih =>
    have hh := (cons_iff.mp h).2.2.2.1
    by_cases hc : c = z
    · subst c;exact hh
    rw [head_app_of_ne x hc] at hh
    exact (ih (cons_iff.mp h).2.2.1 hc).trans hh

theorem Form.ge (h : Form (app p x)) (ht : t ∈ summands p) : head x ≤ t := by
  induction p with
  | z => contradiction
  | psi a b c _ _ ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · exact h.bound (by simp)
    exact ih (cons_iff.mp h).2.2.1 ht

theorem sum_eq (h : ∀ q ∈ summands p, head x ≤ q) : add p x = app p x := by
  induction p with
  | z => rfl
  | psi a b c _ _ ih =>
    cases x with
    | z => simp
    | psi d e f =>
      rw [add_psi_psi,if_neg (not_lt_of_ge (show psi d e z ≤ psi a b z from h _ List.mem_cons_self)),app_psi,
        ih (fun _ he => h _ (List.mem_cons_of_mem _ he))]

theorem Form.sum (h : Form (app p x)) : add p x = app p x :=
  sum_eq (fun _ ht => h.ge ht)

theorem Form.plus (hp : Form p) (hx : Form x) : Form (add p x) := by
  induction hp with
  | zero => exact hx
  | @cons a b c ha hb hc hl hf _ _ ih =>
    cases x with
    | z => rw [add_z_right];exact .cons ha hb hc hl hf
    | psi d e f =>
      rw [add_psi_psi]
      split
      · exact hx
      rename_i hh
      refine .cons ha hb ih ?_ hf
      cases c with
      | z => exact le_of_not_gt hh
      | psi =>
        rw [add_psi_psi];split
        · exact le_of_not_gt hh
        exact hl

theorem Form.low (hx : Form x) (h : head x < Om w) : AllLt w x := by
  induction hx with
  | zero => trivial
  | cons _ _ _ hl _ _ _ ih => exact ⟨h,ih (hl.trans_lt h)⟩

theorem Form.cut_eq (hx : Form x) (w : T) : cut w x = (split x (Om w)).1 := by
  induction hx with
  | zero => rfl
  | @cons a b c ha hb hc hl hf _ _ ih =>
    by_cases h : psi a b z < Om w
    · rw [cut_allLt (show AllLt w (psi a b c) from ⟨h,hc.low (hl.trans_lt h)⟩),split,if_pos (show lt _ _ = true from h)]
    rw [cut,if_neg (fun e => h e.2),ih,split,if_neg (show ¬ lt _ _ = true from h)]

#print axioms Form.plus
#print axioms Form.cut_eq
end Ytosk.Inverse.Weak

