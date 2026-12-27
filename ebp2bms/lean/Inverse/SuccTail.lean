import Inverse.SuccBare

/-! # Prefixes ending inside the last copy -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)


structure Tail (N : Mat) (d r : Nat) (a x y : T) : Prop where
  pos : 0 < N.length
  root : col N 0 = (d,r,0)
  depth : ∀ {i}, i < N.length → entry N 0 i = d+i
  nextCol : 1 < N.length → col N 1 = (d+1,r+1,0)
  read : ∀ {P M : Mat} {ρ : Valn}, M = P ++ N → Cons M ρ →
    (1 < N.length → ρ.v P.length = a) → bare M ρ P.length = x →
    isOT y = true → ρ.o P.length = y

namespace Tail
theorem tip (d r : Nat) (a x : T) :
    Tail [(d,r,0)] d r a x (Om x) := by
  refine ⟨by simp,rfl,?_,by simp,?_⟩
  · intro i hi;rw [show i = 0 by simpa using hi];rfl
  intro P M ρ he hc _ hv ho
  have hl : P.length+1 = M.length := by simp [he]
  have ht : entry M 2 P.length = 0 :=
    e2_of_col (by rw [he];exact Blocks.col_right P [(d,r,0)] 0 : col M P.length = (d,r,0))
  have hh : ρ.v P.length = x := by
    have hu : upg M P.length = none := by rw [upg,if_pos (.inr (.inr hl))]
    rw [(hc _ (by omega : P.length < M.length)).2,vRhs,ht,if_pos rfl,hu]
    exact hv
  rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hh,children_last_nil hl,List.map_nil,sumN_nil]
  exact sf_ot ho

theorem last (d r k : Nat) (a x : T) :
    Tail (cell d r k) d r a x (psi a (height a k) z) := by
  refine ⟨by simp,rfl,fun hi => cell_depth hi,by intro;rw [cell,rail_head];rfl,?_⟩
  intro P M ρ he hc hv _ ho
  have ht : M = P ++ train d r k 1 := by
    rw [train_next,show train _ _ _ 0 = [] from rfl,List.append_nil,he]
  exact (train_view ht).through (x := z) hc (hv (by simp)) (.inl ⟨by rw [he,List.length_append,cell_len],rfl⟩) ho

variable (h : Tail N d r a x y)
include h

theorem view (he : M = P ++ N) (hl : 1 < N.length) : Train M P.length d r 0 0 := by
  have hh : train d r 0 1 = cell d r 0 := by
    rw [train_next,show train _ _ _ 0 = [] from rfl,List.append_nil]
  refine ⟨le_rfl,by omega,by rw [he,List.length_append,hh,cell_len];omega,?_,?_⟩
  · intro i hi hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [he,List.length_append] at hi'
    rw [he,Blocks.ent_right,h.depth (Nat.lt_of_add_lt_add_left hi'),Nat.add_sub_cancel_left]
  intro i hi
  rw [hh,cell_len] at hi
  rw [he,Blocks.col_right,hh]
  match i with
  | 0 => exact h.root
  | 1 => exact h.nextCol hl
  | i+2 => omega

omit h in
theorem prepend (h : Tail N (d+(n+2)) r a x y) :
    Tail (cell d r n ++ N) d r a x (psi a (tower (succ a) y (n+1)) z) := by
  have hd : ∀ {i}, i < (cell d r n ++ N).length → entry (cell d r n ++ N) 0 i = d+i := by
    intro i hi
    by_cases hl : i < (cell d r n).length
    · rw [← entry_take _ _ hl,List.take_left,cell_depth hl]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [List.length_append] at hi
    rw [Blocks.ent_right,h.depth (Nat.lt_of_add_lt_add_left hi),cell_len,Nat.add_assoc]
  refine ⟨by simp,rfl,@hd,by intro;rw [cell,rail_head];rfl,?_⟩
  intro P M ρ he hc hv hb ho
  have h₀ := hv (by simp;omega)
  have ht : Train M P.length d r n 0 := by
    have hh : train d r n 1 = cell d r n := by
      rw [train_next,show train _ _ _ 0 = [] from rfl,List.append_nil]
    refine ⟨le_rfl,by omega,by simp [he,hh],?_,?_⟩
    · intro i hi hi'
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [he,List.length_append] at hi'
      rw [he,Blocks.ent_right,hd (Nat.lt_of_add_lt_add_left hi'),Nat.add_sub_cancel_left]
    intro i hi
    rw [hh] at hi
    rw [he,Blocks.col_right,hh,← col_take _ hi,List.take_left]
  rw [← List.append_assoc] at he
  have hp : (P ++ cell d r n).length = P.length+(n+2) := by simp
  have hr : col M (P.length+(n+2)) = (d+(n+2),r,0) := by
    rw [← hp,he];exact (Blocks.col_right _ _ 0).trans h.root
  have hl : P.length+(n+2) < M.length := by rw [he,List.length_append,hp];exact Nat.lt_add_of_pos_right h.pos
  apply ht.through (x := y) hc h₀
  · refine .inr ⟨hl,e2_of_col hr,?_⟩
    rw [← hp]
    apply h.read he hc
    · intro hlen
      have g := h.view he hlen
      rw [hp] at g ⊢
      exact (ht.again g hc).trans h₀
    · rw [hp];exact (ht.bare_eq hl (e1_of_col hr)).trans hb
    exact base_ot (s := succ a) (n := n+1) (isOT_arg ho)
  exact ho

theorem finish (n d' : Nat) (he : d = d'+(n+2)) :
    Under (cell d' r n ++ N) d' r a x (succ a) (tower (succ a) y n) := by
  subst d
  have hh := h.prepend
  have hl : 1 < (cell d' r n ++ N).length := by simp;omega
  refine ⟨⟨hl,hh.root,⟨_,hh.nextCol hl⟩,fun _ hi hi' => by rw [hh.depth hi'];omega⟩,lt_succ_self _,?_⟩
  intro P M ρ hm hc hv hb ha hg
  exact hh.read hm hc (fun _ => hv) hb (hg.valid ha)

end Tail
#print axioms Tail.finish
end Ytosk.Inverse.Index.SuccTower
