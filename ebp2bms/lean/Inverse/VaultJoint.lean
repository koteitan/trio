import Inverse.VaultFreeCut

/-! # Two continuations with the same 111, including an incoming upgrade -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

namespace Joint
variable {σ : Valn}

structure Side (N P : Mat) : Prop where
  atom : Atomic N
  pos : 0 < P.length
  size : P.length < N.length
  pre : N.take (P.length+1) = P ++ [(1,1,1)]
  after : ∀ i j, P.length ≤ i → i < N.length → upg N i = some j → P.length < j

namespace Side
variable (h : Side N P) (g : Side M P)
include h

theorem take : N.take P.length = P := by
  have he := congrArg (List.take P.length) h.pre
  rw [List.take_take,Nat.min_eq_left (by omega),List.take_left] at he;exact he

theorem start : col N P.length = (1,1,1) := by
  rw [← col_take N (Nat.lt_succ_self P.length),h.pre];exact Blocks.col_right P [(1,1,1)] 0

theorem child (hi : i < P.length) (hn : 0 < i) (hj : j ∈ children N i) : j < P.length := by
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  obtain ⟨hu,hv,hw⟩ := (par0_spec _).mp hp
  have := h.atom.2 _ hn (hu.trans hl)
  have hb := e0_of_col h.start
  by_contra! hh
  rcases hh.eq_or_lt with rfl|hh
  · omega
  have := hw _ hi hh;omega

theorem kids (hi : i < P.length) (hn : 0 < i) : children N i = children P i := by
  have hh := children_take N P.length i
  rw [h.take,List.filter_eq_self.mpr (fun _ hj => decide_eq_true (h.child hi hn hj))] at hh
  exact hh.symm

theorem col_eq (hi : i < P.length) : col N i = col P i := by
  rw [← col_take N hi,h.take]

theorem top (hi : i < P.length) (hn : 0 < i) : topped N i = topped P i := by
  unfold topped
  rw [h.kids hi hn]
  cases he : (children P i).getLast? with
  | none => rfl
  | some j =>
    simp only
    rw [h.col_eq (mem_children (List.mem_of_getLast? he)).2,← bump_take N hi,h.take]

theorem upgrade (hi : i < P.length) : upg N i = upg (P ++ [(1,1,1)]) i := by
  rw [← upg_take N (by omega : i+1 < P.length+1),h.pre]

theorem is_upgrade (hi : i ≤ P.length) :
    isUpg N i = true ↔ ∃ j, j < P.length ∧ upg (P ++ [(1,1,1)]) j = some i := by
  rw [isUpg,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,hu⟩
    have hv : upg N j = some i := by simpa using hu
    have hl : j < P.length := lt_of_not_ge (fun hh => hi.not_gt (h.after j i hh (List.mem_range.mp hj) hv))
    exact ⟨j,hl,(h.upgrade hl).symm.trans hv⟩
  rintro ⟨j,hj,hu⟩
  exact ⟨j,List.mem_range.mpr (hj.trans h.size),by simp [h.upgrade hj,hu]⟩

include g

theorem term (hi : i < P.length) (hj : j < P.length) (hp : 0 < j) :
    cnt N ρ i j = cnt M ρ i j := by
  have hh : isUpg N j = isUpg M j := Bool.eq_iff_iff.mpr ((h.is_upgrade hj.le).trans (g.is_upgrade hj.le).symm)
  unfold cnt
  rw [h.col_eq hj,g.col_eq hj,← bump_take N hi,← bump_take M hi,h.take,g.take,hh,h.top hj hp,g.top hj hp]

theorem same_o (hi : i < P.length) (hn : 0 < i) : oRhs N ρ i = oRhs M ρ i := by
  unfold oRhs
  rw [h.kids hi hn,g.kids hi hn]
  have he : ∀ j ∈ children P i, cnt N ρ i j = cnt M ρ i j :=
    fun _ hj => h.term g hi (mem_children hj).2 (hn.trans (mem_children hj).1)
  rw [List.map_congr_left he]

theorem same_v (hz : entry N 1 0 = 0) (hi : i < P.length) : vRhs N ρ i = vRhs M ρ i := by
  unfold vRhs
  have h1 : entry N 1 i = entry M 1 i := e1_of_col ((h.col_eq hi).trans (g.col_eq hi).symm)
  have h2 : entry N 2 i = entry M 2 i := e2_of_col ((h.col_eq hi).trans (g.col_eq hi).symm)
  rcases Nat.eq_zero_or_pos i with rfl|hn
  · rw [← h1,hz,if_pos rfl,if_pos rfl]
  rw [h1,h2,← par_take N 1 i hi,← par_take M 1 i hi,h.take,g.take,h.upgrade hi,g.upgrade hi,h.kids hi hn,g.kids hi hn]
  have he : ∀ j ∈ children P i, bumpTerm N ρ i j = bumpTerm M ρ i j := by
    intro j hj
    obtain ⟨hu,hl⟩ := mem_children hj
    unfold bumpTerm
    rw [h.col_eq hl,g.col_eq hl,← bump_take N hi,← bump_take M hi,h.take,g.take,
      h.kids hl (hn.trans hu),g.kids hl (hn.trans hu)]
  rw [List.map_congr_left he]
end Side

#print axioms Side.same_v
end Joint
end Projection
end Ytosk.Inverse.Incline
