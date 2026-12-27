import Inverse.Gates

/-! # Forests built from psi_1 with countable terms at the ends of sums -/
namespace Ytosk.Inverse.Woods
open T Forest Graft
open Stack (Tree)
open Groups (liftBy lift_length)
variable {P A B C M N L R : Mat} {x y u v b : T} {d n : Nat} {F : T → T}

/-- A node at depth d contributes psi_1 of its children's value.
A countable summand is represented by an entire shifted standard matrix. -/
inductive Word : Nat → Mat → T → Prop
  | ground {d : Nat} {M : Mat} {x : T} : Tree M x → Word d (liftBy d M) x
  | cons {d : Nat} {L R : Mat} {x y : T} : Word (d+1) L x → Word d R y →
      Word d ((d,1,0)::(L ++ R)) (psi one x y)

inductive Full : Nat → Mat → T → Prop
  | nil {d : Nat} : Full d [] z
  | snoc {d : Nat} {L R : Mat} {x y : T} : Full d L x → Word (d+1) R y →
      Full d (L ++ (d,1,0)::R) (app x (Low.part y))

theorem lift_nil (d : Nat) : liftBy d [] = [] := by simp [Groups.lift_shift,TRIO.shiftr01]

theorem Word.nil (d : Nat) : Word d [] z := by
  have ht : Tree [] z := Tree.two (Interval.high_step 0)
  rw [← lift_nil d]; exact .ground ht

theorem Word.single (h : Word (d+1) M x) : Word d ((d,1,0)::M) (Low.part x) := by
  simpa using Word.cons h (Word.nil d)

theorem Full.join (h : Full d L x) (hw : Word d R y) : Word d (L ++ R) (app x y) := by
  induction h generalizing R y with
  | nil => exact hw
  | snoc h ht ih =>
    rw [List.append_assoc,List.cons_append,app_assoc]
    exact ih (Word.cons ht hw)

theorem Full.word (h : Full d M x) : Word d M x := by
  simpa using h.join (Word.nil d)

theorem Full.copies (h : Word (d+1) M x) (n : Nat) :
    Full d ((List.range n).flatMap (fun _ => (d,1,0)::M)) (mulT (Low.part x) n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have he : mulT (Low.part x) (n+1) = app (mulT (Low.part x) n) (Low.part x) := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih =>
        change app (Low.part x) (mulT (Low.part x) (n+1)) =
          app (app (Low.part x) (mulT (Low.part x) n)) (Low.part x)
        rw [app_assoc,ih]
    rw [List.range_succ,List.flatMap_append,he]
    simpa using ih.snoc h

theorem Full.prepend (h : Word (d+1) M x) (hs : Full d L y) :
    Full d ((d,1,0)::(M ++ L)) (psi one x y) := by
  induction hs with
  | nil => simpa using Full.snoc .nil h
  | snoc hs hv ih =>
    rw [← List.append_assoc]
    exact ih.snoc hv

theorem Word.split (h : Word d M x) :
    (∃ L R a y, M = L ++ liftBy d R ∧ x = app a y ∧ Full d L a ∧ Tree R y ∧ R ≠ []) ∨
      Full d M x := by
  induction h with
  | @ground d R y ht =>
    by_cases hh : R = []
    · subst R; rw [← ht.eval,lift_nil]; exact .inr .nil
    exact .inl ⟨[],R,z,y,rfl,rfl,.nil,ht,hh⟩
  | @cons d L R a b ha hb _ ih =>
    rcases ih with ⟨Q,S,u,v,rfl,rfl,hq,hs,hn⟩|hr
    · refine .inl ⟨_,S,_,v,?_,rfl,Full.prepend ha hq,hs,hn⟩
      simp [List.append_assoc]
    exact .inr (Full.prepend ha hr)

/-- The prefix before the active summand and the term with one argument left open. -/
inductive Hole (P : Mat) (b : T) : Mat → Nat → (T → T) → Prop
  | root {L : Mat} {a : T} : Full 1 L a →
      Hole P b (P ++ L) 1 (fun y => psi z (app b (app a y)) z)
  | child {A : Mat} {d : Nat} {F : T → T} {L : Mat} {a : T} : Hole P b A d F → Full (d+1) L a →
      Hole P b (A ++ (d,1,0)::L) (d+1) (fun y => F (Low.part (app a y)))

def Represents (P : Mat) (b : T) (N : Mat) (v : T) :=
  ∃ M x, Word 1 M x ∧ N = P ++ M ∧ v = psi z (app b x) z

namespace Hole
variable (h : Hole P b A d F)
include h

theorem fill (hw : Word d M x) : Represents P b (A ++ M) (F x) := by
  induction h generalizing M x with
  | root hs => exact ⟨_,_,hs.join hw,List.append_assoc ..,rfl⟩
  | child _ hs ih =>
    rw [List.append_assoc,List.cons_append]
    exact ih (hs.join hw).single

theorem empty : Represents P b A (F z) := by simpa using h.fill (Word.nil d)

theorem mono : StrictMono F := by
  induction h with
  | root =>
    intro x y he
    exact wrap_lt _ ((app_lt_app_left_iff _).mpr he)
  | child _ _ ih =>
    intro x y he
    exact ih (Low.part_lt ((app_lt_app_left_iff _).mpr he))

theorem arg_ot (ho : isOT (F x) = true) : isOT x = true := by
  induction h generalizing x with
  | root => exact isOT_app_right (isOT_app_right (isOT_arg ho))
  | child _ _ ih => exact isOT_app_right (isOT_arg (ih ho))

theorem pos : 0 < d := by cases h <;> omega

theorem fs_omega (hx : x ≠ z) (hc : cof x = .omega) (i : Nat) :
    cof (F x) = .omega ∧ fs (F x) (natT i) = F (fs x (natT i)) := by
  have aux (a c t : T) (hn : t ≠ z) (ht : cof t = .omega) :
      cof (psi a (app c t) z) = .omega ∧
        fs (psi a (app c t) z) (natT i) = psi a (app c (fs t (natT i))) z := by
    have hs : isSucc (app c t) = false := by
      rw [isSucc_app _ hn]
      exact Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [ht] at this; contradiction)
    have he : app c t ≠ z := fun h => hn (app_eq_z h).2
    rw [cof,fs,if_neg he,if_neg (by rw [hs]; simp),cof_app _ hn,ht]
    simp [he,hs,fs_app _ hn]
  induction h generalizing x with
  | @root L a _ =>
    simp only [← app_assoc]
    exact aux z (app b a) x hx hc
  | @child A d F L a _ _ ih =>
    have hh := aux one a x hx hc
    exact ⟨(ih (by simp : psi one (app a x) z ≠ z) hh.1).1,
      (ih (by simp : psi one (app a x) z ≠ z) hh.1).2.trans (congrArg F hh.2)⟩

theorem big (hx : x ≠ z) (hc : cof x = .big z) (n : Nat) :
    cof (F x) = .omega ∧ fs (F x) (natT n) =
      F (fs x ((fun u => F (fs x u))^[n] z)) := by
  have aux (a t : T) (hn : t ≠ z) (ht : cof t = .big z) :
      app a t ≠ z ∧ isSucc (app a t) = false ∧ cof (app a t) = .big z := by
    refine ⟨fun h => hn (app_eq_z h).2,?_,by rw [cof_app _ hn,ht]⟩
    rw [isSucc_app _ hn]
    exact Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [ht] at this; contradiction)
  induction h generalizing x with
  | @root L a _ =>
    simp only [← app_assoc]
    obtain ⟨hn,hs,ht⟩ := aux (app b a) x hx hc
    have hg (m : Nat) : gam z (app (app b a) x) m =
        (fun u => psi z (app (app b a) (fs x u)) z)^[m] z := by
      induction m with
      | zero => rfl
      | succ m ih => rw [gam,ih,fs_app _ hx,Function.iterate_succ_apply']
    refine ⟨?_,?_⟩
    · rw [cof,if_neg hn,if_neg (by rw [hs]; decide),ht]; rfl
    rw [fs_psi_diag hn ht (by decide),hg,fs_app _ hx]
  | @child A d F L a h hs ih =>
    obtain ⟨hn,hs,ht⟩ := aux a x hx hc
    have he : cof (Low.part (app a x)) = .big z := by
      rw [Low.part,cof,if_neg hn,if_neg (by rw [hs]; decide),ht]; rfl
    have hf (t : T) : fs (Low.part (app a x)) t = Low.part (app a (fs x t)) := by
      rw [Low.part,fs,if_neg hn,if_neg (by rw [hs]; decide),ht]
      simp only [show lt z one = true from rfl,if_true,fs_app _ hx]; rfl
    simpa only [hf] using ih (by simp [Low.part] : Low.part (app a x) ≠ z) he

theorem diagonal (n : Nat) :
    cof (F (Om one)) = .omega ∧ fs (F (Om one)) (natT n) = F^[n+1] z := by
  have he : ∀ u, fs (Om one) u = u := fun _ => rfl
  simpa only [he,Function.iterate_succ_apply'] using h.big (x := Om one) (by decide) rfl n

end Hole
#print axioms Hole.diagonal
#print axioms Hole.fs_omega
end Ytosk.Inverse.Woods
