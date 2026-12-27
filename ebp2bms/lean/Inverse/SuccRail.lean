import Inverse.SuccDiagonal

/-! # The portion copied at a tower with successor subscript -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Groups (liftBy lift_shift)
open Levels (copies)
def cell (d r n : Nat) : Mat := [(d,r,0)] ++ rail (d+1) (r+1) (n+1)

def train (d r n j : Nat) := copies (cell d r n) (n+2) j

@[simp] theorem cell_len (d r n : Nat) : (cell d r n).length = n+2 := by simp [cell]

theorem shift_cell (d r n j : Nat) : liftBy j (cell d r n) = cell (d+j) r n := by
  simp [cell,rail,lift_shift,TRIO.shiftr01,List.map_map,Function.comp_def,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem train_next (d r n j : Nat) :
    train d r n (j+1) = cell d r n ++ train (d+(n+2)) r n j := by
  rw [train,Normal.next_copy,train,copies,copies,lift_shift,TRIO.shiftr01,List.map_flatMap]
  congr 1
  congr 1
  funext i
  rw [← TRIO.shiftr01, ← lift_shift]
  rw [shift_cell,shift_cell,shift_cell,Nat.add_right_comm]

theorem cell_depth (hi : i < (cell d r n).length) : entry (cell d r n) 0 i = d+i := by
  match i with
  | 0 => rfl
  | i+1 =>
    rw [cell_len] at hi
    rw [cell,show i+1 = [(d,r,0)].length+i by simp;omega,Blocks.ent_right,
      e0_of_col (rail_col (by omega))]
    simp;omega

theorem train_depth (hi : i < (train d r n j).length) : entry (train d r n j) 0 i = d+i := by
  induction j generalizing d i with
  | zero => contradiction
  | succ j ih =>
    rw [train_next] at hi ⊢
    by_cases h : i < (cell d r n).length
    · rw [← entry_take _ _ h,List.take_left,cell_depth h]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [List.length_append] at hi
    rw [Blocks.ent_right,ih (Nat.lt_of_add_lt_add_left hi),cell_len,Nat.add_assoc]

structure Train (M : Mat) (p d r n j : Nat) (t : Nat := M.length) : Prop where
  bound : t ≤ M.length
  stop : t < M.length → entry M 0 t ≤ d
  len : p+(train d r n (j+1)).length ≤ t
  level : ∀ {i}, p ≤ i → i < t → entry M 0 i = d+(i-p)
  atCol : ∀ i, i < (train d r n (j+1)).length → col M (p+i) = col (train d r n (j+1)) i

theorem train_view (he : M = P ++ train d r n (j+1)) : Train M P.length d r n j :=
  ⟨le_rfl,by omega,by rw [he,List.length_append],by
    intro i hi hl
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [he,List.length_append] at hl
    rw [he,Blocks.ent_right,train_depth (Nat.lt_of_add_lt_add_left hl),Nat.add_sub_cancel_left],
    fun _ _ => by rw [he,Blocks.col_right]⟩

namespace Train
variable (h : Train M p d r n j t)
include h

theorem size : p+n+2 ≤ t := by
  have hl := h.len
  rw [train_next,List.length_append,cell_len] at hl;omega

theorem get (hi : i < n+2) : col M (p+i) = col (cell d r n) i := by
  rw [h.atCol _ (by rw [train_next,List.length_append,cell_len];omega),train_next,
    ← col_take _ (by rw [cell_len];exact hi : i < (cell d r n).length),List.take_left]

theorem root : col M p = (d,r,0) := h.get (i := 0) (by omega)

theorem railAt (hi : i ≤ n) : col M (p+1+i) = (d+1+i,r+1,0) := by
  rw [Nat.add_assoc,h.get (by omega),cell]
  exact (Blocks.col_right [(d,r,0)] _ i).trans (rail_col (by omega))

theorem par0 (hi : p ≤ i) (hl : i+1 < t) : par M 0 (i+1) = some i := by
  rw [par0_spec,h.level hi (by omega),h.level (by omega) hl]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem only (hi : p ≤ i) (hl : i+1 < t) : children M i = [i+1] := by
  apply children_eq_of (by simp)
  intro q
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hq,hp⟩
    obtain ⟨hl',hv,ht⟩ := (par0_spec _).mp hp
    have hq' : q < t := by
      by_contra! hle
      have hs := h.stop (by omega)
      rw [h.level hi (by omega)] at hv
      rcases hle.eq_or_lt with e|h'
      · subst q;omega
      have := ht t (by omega) h';omega
    by_contra hn
    have := ht (i+1) (by omega) (by omega)
    rw [h.level (by omega) hl,h.level (by omega) hq'] at this;omega
  rintro rfl
  exact ⟨hl.trans_le h.bound,h.par0 hi hl⟩

end Train

theorem Train.more (h : Train M p d r n (j+1) t) : Train M (p+(n+2)) (d+(n+2)) r n j t := by
  have hl := h.len
  rw [train_next,List.length_append,cell_len] at hl
  refine ⟨h.bound,fun e => (h.stop e).trans (Nat.le_add_right _ _),by omega,?_,?_⟩
  · intro i hi hi'
    rw [h.level (by omega) hi'];omega
  intro i hi
  rw [Nat.add_assoc,h.atCol _ (by rw [train_next,List.length_append,cell_len];omega),
    train_next,← cell_len d r n,Blocks.col_right,cell_len]


theorem expand_cell (P : Mat) (d r n m : Nat) :
    expand (P ++ cell d r (n+1)) m = P ++ train d r n m := by
  let M := P ++ cell d r (n+1)
  have hr : Rail M (P.length+1) (d+1) r (n+1) := by
    rw [show P.length+1 = (P ++ [(d,r,0)]).length by simp]
    exact railway (Q := []) (by simp [M,cell]) (by simp)
  have hb : col M P.length = (d,r,0) := Blocks.col_right P (cell d r (n+1)) 0
  have ht := hr.atCol 0 (by omega)
  have hp : par M 0 (P.length+1) = some P.length :=
    (par0_spec M).mpr ⟨by omega,by rw [e0_of_col hb,e0_of_col ht];omega,by intros;omega⟩
  have hq : par M 1 (P.length+1) = some P.length := by
    rw [par,hp,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hb,e1_of_col ht];omega)]
  have hh := hr.first hq (le_refl (n+1))
  have he : M = P ++ cell d r n ++ [(d+(n+2),r+1,0)] := by
    simp only [M,cell,rail_append,List.append_assoc,List.cons_append,show d+1+(n+1) = d+(n+2) by omega]
  rw [he,show P.length+1+(n+1) = (P ++ cell d r n).length by simp;omega] at hh
  change expand M m = _
  rw [he,OmegaTower.expand_block (k := d) ⟨by simp [cell],rfl⟩ _ hh,Nat.add_sub_cancel_left];rfl


theorem lower (hp : par M 1 p = some i) : entry M 0 i < entry M 0 p := by
  have hh : ∀ u v, Anc0 M u v → u = v ∨ entry M 0 u < entry M 0 v := by
    intro u v h
    induction h with
    | refl => exact .inl rfl
    | step h _ ih =>
      have ht := ((par0_spec M).mp h).2.1
      right
      rcases ih with e|h
      · rw [e];exact ht
      exact lt_trans h ht
  exact (hh _ _ (anc0_of_par _ _ _ _ hp)).resolve_left (par_lt _ _ _ _ hp).ne

namespace Train
variable (h : Train M p d r n j t)
include h

theorem skip {test : Nat → Bool} (hi : i ≤ n+2) (hl : p+i < t)
    (hf : ∀ k < i, test (p+k) = false) :
    climb (par M 0) test (p+i+1) (par M 0 (p+i)) =
      climb (par M 0) test (p+1) (par M 0 p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,h.par0 (by omega) (by omega),climb,hf i (Nat.lt_succ_self _),if_neg (by decide : ¬ false = true)]
    exact ih (by omega) (by omega) (fun k hk => hf _ (by omega))

theorem plain (hi : i < n+2) :
    r ≤ entry M 1 (p+i) ∧ entry M 2 (p+i) = 0 := by
  cases i with
  | zero => rw [Nat.add_zero,e1_of_col h.root,e2_of_col h.root];simp
  | succ i =>
    rw [Nat.add_comm i 1,← Nat.add_assoc,e1_of_col (h.railAt (by omega)),e2_of_col (h.railAt (by omega))]
    simp

theorem one (hi : i ≤ n) : par M 1 (p+1+i) = some p := by
  have ht := h.size
  induction i with
  | zero =>
    rw [Nat.add_zero,par,h.par0 le_rfl (by omega),climb,
      if_pos (by rw [decide_eq_true_eq,e1_of_col h.root,e1_of_col (h.railAt (Nat.zero_le _))];omega)]
  | succ i ih =>
    have hh := ih (by omega)
    rw [par,e1_of_col (h.railAt (i := i) (by omega))] at hh
    rw [par,e1_of_col (h.railAt hi),← Nat.add_assoc,h.par0 (by omega) (by omega),
      climb,e1_of_col (h.railAt (i := i) (by omega)),if_neg (by simp)]
    exact hh

theorem vertical (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hi : i ≤ n) (hn : p+1+i+1 < M.length → entry M 2 (p+1+i+1) = 0) :
    ρ.v (p+1+i) = succ a := by
  have ht := h.size
  have hb := h.bound
  have hu : upg M (p+1+i) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro k hk
    obtain ⟨m,hm,hx,he,hh⟩ := upg_spec hk
    rw [h.one hi] at hm;cases hm
    have hz : entry M 2 k = 0 := by
      rcases hh with rfl|⟨_,hl⟩
      · exact hn (upg_succ_lt hk)
      have := par_lt _ _ _ _ hx
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ k by omega)
      exact (h.plain (by omega)).2
    have := e2_of_col he;omega
  rw [(hc _ (by omega : p+1+i < M.length)).2,vRhs,e1_of_col (h.railAt hi),e2_of_col (h.railAt hi),
    if_neg (by omega),if_pos rfl,h.one hi,vOpt,hv,hu]
  change sf (add a Ytosk.one) = _
  rw [add_one_eq_succ ha,sf_ot (isOT_succ ha)]


theorem again (g : Train M (p+(n+2)) (d+(n+2)) r k m t) (hc : Cons M ρ) :
    ρ.v (p+(n+2)) = ρ.v p := by
  have hl := g.size
  have hb := g.bound
  have ht : par M 1 (p+(n+2)) = par M 1 p := by
    conv => rhs; rw [par]
    conv => lhs; rw [par]
    rw [e1_of_col h.root,e1_of_col g.root]
    exact h.skip le_rfl (by omega) (fun _ hk => decide_eq_false (not_lt_of_ge (h.plain hk).1))
  have hu : upg M (p+(n+2)) = upg M p := by
    by_cases hz : r = 0
    · simp [upg,e1_of_col h.root,e1_of_col g.root,hz]
    rw [upg,upg,e1_of_col h.root,e1_of_col g.root,e2_of_col h.root,e2_of_col g.root,
      if_neg (by omega),if_neg (by omega),ht]
    cases he : par M 1 p with
    | none => rfl
    | some u =>
      have hh := lower he
      rw [e0_of_col h.root] at hh
      have hz := h.railAt (Nat.zero_le n)
      have hz' := g.railAt (Nat.zero_le k)
      simp only [Nat.add_zero] at hz hz'
      simp only [hz,hz',e0_of_col hz,e0_of_col hz',Prod.mk.injEq,Nat.zero_ne_add_one,and_false,if_false]
      have hp (q : Nat) (hq : d < q) (l : Nat) :
          (par M 1 l = some u ∧ col M l = (entry M 0 u + 1,r,entry M 2 u + 1) ∧ entry M 0 l < q) ↔
          (par M 1 l = some u ∧ col M l = (entry M 0 u + 1,r,entry M 2 u + 1)) := by
        refine ⟨fun x => ⟨x.1,x.2.1⟩,fun x => ⟨x.1,x.2,?_⟩⟩
        rw [e0_of_col x.2];omega
      simp only [hp (d+1) (by omega),hp (d+(n+2)+1) (by omega)]
      apply h.skip le_rfl (by omega)
      intro l hi
      apply decide_eq_false
      intro he'
      have := e2_of_col he'.2
      have := (h.plain hi).2
      omega
  rw [(hc _ (by omega : p+(n+2) < M.length)).2,(hc _ (by omega : p < M.length)).2,
    vRhs,vRhs,e1_of_col h.root,e1_of_col g.root,e2_of_col h.root,e2_of_col g.root,ht,hu,if_pos rfl,if_pos rfl]

end Train
#print axioms expand_cell
#print axioms Train.again
end Ytosk.Inverse.Index.SuccTower
