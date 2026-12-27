import Inverse.OmegaDiagonal

/-! # A horizontal repetition inside the last copy -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

def train (d r n j : Nat) := copies (cell d r n) (n+3) j

@[simp] theorem cell_len (d r n : Nat) : (cell d r n).length = n+3 := by simp [cell]

theorem shift_cell (d r n j : Nat) : liftBy j (cell d r n) = cell (d+j) r n := by
  simp [cell,rail,lift_shift,TRIO.shiftr01,List.map_map,Function.comp_def,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem train_next (d r n j : Nat) :
    train d r n (j+1) = cell d r n ++ train (d+(n+3)) r n j := by
  rw [train,Normal.next_copy,train,copies,copies,lift_shift,TRIO.shiftr01,List.map_flatMap]
  congr 1
  congr 1
  funext i
  rw [← TRIO.shiftr01, ← lift_shift]
  rw [shift_cell,shift_cell,shift_cell,Nat.add_right_comm]

theorem cell_depth (hi : i < (cell d r n).length) : entry (cell d r n) 0 i = d+i := by
  match i with
  | 0 | 1 => rfl
  | i+2 =>
    rw [cell_len] at hi
    rw [cell,show i+2 = [(d,r,0),(d+1,r+1,1)].length+i by simp;omega,Blocks.ent_right,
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

def Context (M : Mat) (ρ : Valn) (p r : Nat) :=
  r = 0 ∨ ∃ q, q ∈ ancL M p ∧ entry M 1 q + 1 = r ∧ ρ.v q = natT (r-1) ∧
    ∀ i ∈ ancL M p, q < i → r ≤ entry M 1 i ∧ (entry M 1 i = r → entry M 2 i = 0)

theorem Context.along (h : Context M ρ p r) (hp : par M 0 t = some p)
    (he : r ≤ entry M 1 p) (hs : entry M 1 p = r → entry M 2 p = 0) : Context M ρ t r := by
  rcases h with hz|⟨q,hq,hv,hv',hh⟩
  · exact .inl hz
  right
  rw [ancL_eq hp]
  refine ⟨_,List.mem_cons_of_mem _ hq,hv,hv',?_⟩
  intro i hi hi'
  rcases List.mem_cons.mp hi with rfl|hi
  · exact ⟨he,hs⟩
  exact hh i hi hi'

theorem Context.sub (h : Context M ρ p r) (hc : Cons M ρ) (hl : p < M.length)
    (he : col M p = (d,r,0)) (hn : col M (p+1) = (d+1,r+1,1)) : ρ.v p = natT r := by
  rw [(hc p hl).2,vRhs,e1_of_col he,e2_of_col he]
  by_cases hz : r = 0
  · rw [if_pos hz,hz];rfl
  obtain ⟨q,hq,hv,hv',hh⟩ := h.resolve_left hz
  have hp : par M 1 p = some q := by
    rw [par1_some_iff,e1_of_col he]
    exact ⟨hq,by omega,fun i hi hi' => (hh _ hi hi').1⟩
  have hu : upg M p = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro i hi
    obtain ⟨u,hu,hi',he',ha⟩ := upg_spec hi
    rw [hp] at hu;cases hu
    have hd : entry M 1 i = r := (e1_of_col he').trans (e1_of_col he)
    rcases ha with rfl|⟨ha,hl'⟩
    · rw [e1_of_col hn] at hd;omega
    have hmem : i ∈ ancL M p := by
      obtain ⟨S,he,_⟩ := ancL_through ha hl'.ne
      rw [he]
      simp
    have := (hh _ hmem (par_lt _ _ _ _ hi')).2 hd
    have := e2_of_col he'
    omega
  rw [if_neg hz,if_pos rfl,hp,vOpt,hv',hu]
  change sf (add _ one) = _
  rw [nat_succ,idx,Nat.sub_add_cancel (by omega),sf_ot (isOT_natT _)]

structure Train (M : Mat) (p d r n j : Nat) : Prop where
  len : p+(train d r n (j+1)).length ≤ M.length
  level : ∀ {i}, p ≤ i → i < M.length → entry M 0 i = d+(i-p)
  atCol : ∀ i, i < (train d r n (j+1)).length → col M (p+i) = col (train d r n (j+1)) i

theorem train_view (he : M = P ++ train d r n (j+1)) : Train M P.length d r n j :=
  ⟨by rw [he,List.length_append],by
    intro i hi hl
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [he,List.length_append] at hl
    rw [he,Blocks.ent_right,train_depth (Nat.lt_of_add_lt_add_left hl),Nat.add_sub_cancel_left],
    fun _ _ => by rw [he,Blocks.col_right]⟩

namespace Train
variable (h : Train M p d r n j)
include h

theorem size : p+n+3 ≤ M.length := by
  have hl := h.len
  rw [train_next,List.length_append,cell_len] at hl;omega

theorem get (hi : i < n+3) : col M (p+i) = col (cell d r n) i := by
  rw [h.atCol _ (by rw [train_next,List.length_append,cell_len];omega),train_next,
    ← col_take _ (by rw [cell_len];exact hi : i < (cell d r n).length),List.take_left]

theorem root : col M p = (d,r,0) := h.get (i := 0) (by omega)
theorem tag : col M (p+1) = (d+1,r+1,1) := h.get (i := 1) (by omega)
theorem railAt (hi : i ≤ n) : col M (p+2+i) = (d+2+i,r+1,0) := by
  rw [Nat.add_assoc,h.get (by omega),cell]
  exact (Blocks.col_right [(d,r,0),(d+1,r+1,1)] _ i).trans (rail_col (by omega))

theorem par0 (hi : p ≤ i) (hl : i+1 < M.length) : par M 0 (i+1) = some i := by
  rw [par0_spec,h.level hi (by omega),h.level (by omega) hl]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem only (hi : p ≤ i) (hl : i+1 < M.length) : children M i = [i+1] := by
  apply children_eq_of (by simp)
  intro q
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hq,hp⟩
    obtain ⟨hl',_,ht⟩ := (par0_spec _).mp hp
    by_contra hn
    have := ht (i+1) (by omega) (by omega)
    rw [h.level (by omega) hl,h.level (by omega) hq] at this;omega
  rintro rfl
  exact ⟨hl,h.par0 hi hl⟩

theorem later (hi : 0 < i) (hl : i < n+3) :
    entry M 1 (p+i) = r+1 ∧ (i ≠ 1 → entry M 2 (p+i) = 0) := by
  match i with
  | 0 => omega
  | 1 => exact ⟨e1_of_col h.tag,by omega⟩
  | i+2 =>
    rw [show p+(i+2) = p+2+i by omega]
    exact ⟨e1_of_col (h.railAt (by omega)),fun _ => e2_of_col (h.railAt (by omega))⟩

theorem advance (hh : Context M ρ p r) (hl : p+(n+3) < M.length) : Context M ρ (p+(n+3)) r := by
  suffices ∀ i ≤ n+3, Context M ρ (p+i) r from this _ le_rfl
  intro i hi
  induction i with
  | zero => exact hh
  | succ i ih =>
    rw [← Nat.add_assoc]
    refine (ih (by omega)).along (h.par0 (by omega) (by omega)) ?_ ?_
    · by_cases he : i = 0
      · rw [he,Nat.add_zero,e1_of_col h.root]
      rw [(h.later (by omega) hi).1];omega
    by_cases he : i = 0
    · subst i;exact fun _ => e2_of_col h.root
    rw [(h.later (by omega) hi).1];omega

theorem tag_one : par M 1 (p+1) = some p := by
  rw [par,h.par0 le_rfl (by have := h.size;omega),climb,
    if_pos (by simp [e1_of_col h.root,e1_of_col h.tag])]

theorem one (hi : i ≤ n) : par M 1 (p+2+i) = some p := by
  have ht := h.size
  induction i with
  | zero =>
    rw [Nat.add_zero,par,h.par0 (by omega) (by omega),climb,
      e1_of_col (h.railAt (Nat.zero_le _)),e1_of_col h.tag,if_neg (by simp),
      h.par0 le_rfl (by omega),climb,e1_of_col h.root,if_pos (by simp)]
  | succ i ih =>
    have hh := ih (by omega)
    rw [par,e1_of_col (h.railAt (i := i) (by omega))] at hh
    rw [par,e1_of_col (h.railAt hi),← Nat.add_assoc,h.par0 (by omega) (by omega),
      climb,e1_of_col (h.railAt (i := i) (by omega)),if_neg (by simp)]
    exact hh

theorem early (hi : i ≤ n) (hl : p+2+i+1 < M.length) (hz : entry M 2 (p+2+i+1) = 0) :
    upg M (p+2+i) = some (p+1) := by
  rw [upg,e1_of_col (h.railAt hi),e2_of_col (h.railAt hi),if_neg (by omega),h.one hi]
  simp only [e0_of_col h.root,e2_of_col h.root]
  rw [if_neg (fun hh => by have := e2_of_col hh.2;omega)]
  generalize he : p+2+i+1 = t
  have ht : d+1 < entry M 0 t := by
    rw [h.level (by omega) (by omega)];omega
  suffices ∀ j ≤ i, climb (par M 0)
      (fun q => decide (par M 1 q = some p ∧ col M q = (d+1,r+1,1) ∧ entry M 0 q < entry M 0 t))
      (p+2+j+1) (par M 0 (p+2+j)) = some (p+1) from he ▸ this i le_rfl
  intro j hj
  induction j with
  | zero =>
    rw [Nat.add_zero,h.par0 (by omega) (by omega),climb,if_pos (by
      rw [decide_eq_true_eq];exact ⟨h.tag_one,h.tag,by rw [e0_of_col h.tag];exact ht⟩)]
  | succ j ih =>
    rw [← Nat.add_assoc,h.par0 (by omega) (by omega),climb,if_neg (by simp [h.railAt (by omega : j ≤ n)])]
    exact ih (by omega)
end Train

theorem Train.more (h : Train M p d r n (j+1)) : Train M (p+(n+3)) (d+(n+3)) r n j := by
  have hl := h.len
  rw [train_next,List.length_append,cell_len] at hl
  refine ⟨by omega,?_,?_⟩
  · intro i hi hi'
    rw [h.level (by omega) hi'];omega
  intro i hi
  rw [Nat.add_assoc,h.atCol _ (by rw [train_next,List.length_append,cell_len];omega),
    train_next,← cell_len d r n,Blocks.col_right,cell_len]

#print axioms Train.early
end Ytosk.Inverse.Index.OmegaTower
