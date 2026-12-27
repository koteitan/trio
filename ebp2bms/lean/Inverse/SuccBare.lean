import Inverse.SuccRank

/-! # Subscripts before and after removing the last upgrade -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Groups Layers
variable {L : List (Mat × T)} {u v : T}

def bare (M : Mat) (ρ : Valn) (p : Nat) :=
  if entry M 1 p = 0 then z else sf (add (vOpt ρ (par M 1 p)) one)

structure Rest (x a : T) : Prop where
  ot : isOT x = true
  le : x ≤ a
  eq : isSucc a = true → x = a

theorem Rest.refl (ha : isOT a = true) : Rest a a := ⟨ha,le_rfl,fun _ => rfl⟩

theorem Rest.unit (ha : isOT a = true) (hd : Placed 0 L) :
    Rest (add a one) (add a (Layers.unit L)) := by
  have hl : one < Layers.unit L := (hd.arg_small.1.outer hd.arg_small.2).pos
  refine ⟨isOT_add ha rfl,(Ytosk.add_lt_add_left a hl).le,?_⟩
  intro he
  have hh : last (add a (Layers.unit L)) = one := beq_iff_eq.mp he
  obtain ⟨u,v,hu⟩ := (single hd).2
  rw [hu,last_add,← hu] at hh
  exact (hl.ne hh.symm).elim

structure Under (M : Mat) (d j : Nat) (a x s y : T) : Prop extends Shape M d j where
  lt : a < s
  value : ∀ {P N : Mat} {ρ : Valn}, N = P ++ M → Cons N ρ → ρ.v P.length = a →
    bare N ρ P.length = x → isOT a = true → Gap s y → ρ.o P.length = psi a (psi s y z) z

theorem Under.plain (h : Under N (d+1) (j+1) (add a one) (add a one) s y) :
    Under ((d,j,0)::N) d j a x s y := by
  have hl := h.len
  have hh : Shape ((d,j,0)::N) d j := by
    refine ⟨by simp;omega,rfl,⟨0,h.root⟩,?_⟩
    rintro (_|i) hi hi'
    · omega
    exact h.later (i := i) (by omega) (by simpa using hi')
  refine ⟨hh,lt_trans (lt_add_principal _ _ _) h.lt,?_⟩
  intro P M ρ he hc hv _ ha hs
  have he' : M = (P ++ [(d,j,0)]) ++ N := by simp [he]
  have hu : M.length = P.length + (N.length+1) := by simp [he]
  have ho := adjacent (d := d) (j := j) (by rw [he];exact Blocks.col_right _ _ 0)
    (by rw [he,Blocks.col_right];exact h.root) (by omega) (by
      intro i hi hi'
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ i by omega)
      rw [he,Blocks.ent_right]
      exact hh.rest _ (by omega) (by simp;omega)) hc hv ha
  have hb : isOT (add a one) = true := isOT_add ha rfl
  have hu : bare M ρ (P.length+1) = add a one := by
    have hf : col M P.length = (d,j,0) := by rw [he];exact Blocks.col_right _ _ 0
    have ht : col M (P.length+1) = (d+1,j+1,0) := by rw [he,Blocks.col_right];exact h.root
    have hp : par M 0 (P.length+1) = some P.length :=
      (par0_spec M).mpr ⟨by omega,by rw [e0_of_col hf,e0_of_col ht];omega,by intros;omega⟩
    have hq : par M 1 (P.length+1) = some P.length := by
      rw [par,hp,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hf,e1_of_col ht];omega)]
    rw [bare,e1_of_col ht,if_neg (by omega),hq,vOpt,hv,sf_ot hb]
  have hr := h.value he' hc (by simpa using ho.1) (by simpa using hu) hb hs
  simp only [List.length_append,List.length_singleton] at hr
  rw [ho.2,hr,sumN_single (hs.valid hb)]
  exact hs.compress ha hb (lt_add_principal _ _ _).le h.lt

theorem Under.cons (h : Under N ((j+1)*2) (j+1) (add a (unit L)) (add a one) s y) (hd : Placed 0 L) :
    Under (block j L ++ N) (j*2) j a x s y := by
  refine ⟨shape_block (.inr h.toShape),lt_trans (unit_gt hd a) h.lt,?_⟩
  intro P M ρ he hc hv _ ha hg
  rw [← List.append_assoc] at he
  have hh := layer he (.inr (.inl h.toShape)) hd.1 hc
  have hl : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hi : P.length + Layers.size 0 L+1 < M.length := by
    rw [he,List.length_append,hl];exact Nat.add_lt_add_left h.len _
  have ht := edge_value hh hc hv ha hd hi (by rw [← hl,he,Blocks.col_right,Nat.add_comm 1];exact h.next)
  have hu : bare M ρ (P ++ block j L).length = add a one := by
    have hi' : P.length+Layers.size 0 L < M.length := by omega
    have hp := hh.extra_one (by unfold Layers.size; omega) hi' (e0_of_col (hh.edge hi')) (e1_of_col (hh.edge hi'))
    rw [hl,bare,e1_of_col (hh.edge hi'),if_neg (by omega),hp,vOpt,hv,sf_ot (show isOT (add a one) = true from isOT_add ha rfl)]
  have hv' := h.value he hc (by rw [hl,ht]) hu (isOT_add ha (single hd).1) hg
  rw [hl] at hv'
  exact hg.prepend hh hc hv ha hd (by omega) h.lt (unit_gt hd a).le hv'


def Plain (x : T) := x = z ∨ ∃ a, x = succ a

theorem plain_add (ha : isOT a = true) : Plain (add a one) :=
  .inr ⟨a,add_one_eq_succ ha⟩

theorem Route.under (h : Route P d r a i k b) (ha : isOT a = true) (hx : Rest x a) (hp : Plain x) :
    ∃ v, Rest v b ∧ Plain v ∧ ∀ Q y s, Under Q i k b v s y → Under (P ++ Q) d r a x s y := by
  induction h generalizing x with
  | nil => exact ⟨_,hx,hp,fun _ _ _ h => h⟩
  | plain _ ih =>
    have ho := isOT_add ha (show isOT one = true from rfl)
    obtain ⟨v,hv,hs,ht⟩ := ih ho (.refl ho) (plain_add ha)
    exact ⟨_,hv,hs,fun _ _ _ h => (ht _ _ _ h).plain⟩
  | unit hd _ ih =>
    obtain ⟨v,hv,hs,ht⟩ := ih (isOT_add ha (single hd).1) (.unit ha hd) (plain_add ha)
    exact ⟨_,hv,hs,fun _ _ _ h => by rw [List.append_assoc];exact (ht _ _ _ h).cons hd⟩

theorem Route.wrap (h : Route P 0 0 z i k b) :
    ∃ v, Rest v b ∧ Plain v ∧ ∀ Q y s, Under Q i k b v s y → Rise (P ++ Q) 0 0 z s y := by
  obtain ⟨v,hv,hp,hh⟩ := h.under rfl (.refl rfl) (.inl rfl)
  refine ⟨_,hv,hp,?_⟩
  intro Q y s hu
  have hs := hh _ _ _ hu
  refine ⟨hs.toShape,hs.lt,?_⟩
  intro A M ρ he hc ha ho hg
  apply hs.value he hc ha _ ho hg
  have ht : col M A.length = (0,0,0) := by rw [he];exact (Blocks.col_right _ _ 0).trans hs.root
  rw [bare,e1_of_col ht,if_pos rfl]

theorem Train.bare_eq (h : Train M p d r n j) (hl : p+(n+2) < M.length)
    (he : entry M 1 (p+(n+2)) = r) :
    bare M ρ (p+(n+2)) = bare M ρ p := by
  have ht : par M 1 (p+(n+2)) = par M 1 p := by
    conv => rhs; rw [par]
    conv => lhs; rw [par]
    rw [e1_of_col h.root,he]
    exact h.skip le_rfl hl (fun _ hk => decide_eq_false (not_lt_of_ge (h.plain hk).1))
  rw [bare,bare,he,e1_of_col h.root,ht]

#print axioms Route.wrap
end Ytosk.Inverse.Index.SuccTower
