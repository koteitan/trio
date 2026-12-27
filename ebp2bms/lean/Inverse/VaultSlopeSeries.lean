import Inverse.VaultSlopeTerm

/-! # Evaluation from right to left in every nonempty expansion -/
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


namespace Panel
variable (b : Panel M k p j L ρ)
include b

theorem right_parent (hl : p+Layers.size k L < M.length)
    (he : entry M 1 (p+Layers.size k L) = j+1) :
    par M 1 (p+Layers.size k L) = some p := by
  rw [par,b.at_edge hl,climb,he,e1_of_col b.root,if_pos (by simp)]

theorem right_free (hl : p+Layers.size k L < M.length)
    (he : entry M 1 (p+Layers.size k L) = j+1) :
    upg M (p+Layers.size k L) = none := by
  cases hu : upg M (p+Layers.size k L) with
  | none => rfl
  | some c =>
    obtain ⟨m,hm,_,hh,he'⟩ := upg_spec hu
    rw [b.right_parent hl he] at hm; cases hm
    have ht := e0_of_col hh
    rw [e0_of_col b.root] at ht
    rcases he' with rfl|⟨hg,hg'⟩
    · have := b.beyond (p+Layers.size k L+1) (by omega) (upg_succ_lt hu); omega
    have hv := anc0_e0_lt hg hg'.ne
    rw [b.edge hl] at hv
    omega

end Panel
namespace Outline
variable (h : Outline M k m L) (d : Placed k L) (hc : Cons M ρ)
include h d hc

theorem subscript (hj : j < m) : ρ.v (start k L j) = natT j := by
  induction j with
  | zero =>
    rw [(hc _ (h.root_lt hj)).2,vRhs,e1_of_col (h.head hj),if_pos rfl]; rfl
  | succ j ih =>
    have hj' : j < m := by omega
    have g := h.block d.1 hc hj'
    have hl := h.root_lt hj
    have he := e1_of_col (h.head hj)
    rw [start_succ] at hl he
    have hp := g.right_parent hl he
    have hu := g.right_free hl he
    rw [← start_succ] at hp hu
    rw [(hc _ (h.root_lt hj)).2,vRhs,e1_of_col (h.head hj),e2_of_col (h.head hj),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,ih hj',hu]
    simp only [Strip.add_nat,sf_ot (isOT_natT _)]

theorem last (he : j+1 = m) :
    ρ.o (start k L j) = psi (natT j) (high L k 1) z := by
  have hj : j < m := by omega
  have g := h.block d.1 hc hj
  rw [(hc _ (h.root_lt hj)).1,oRhs,h.subscript d hc hj,g.roots,← start_succ,List.map_append,
    if_neg (by rw [he,h.len];exact lt_irrefl _),List.map_nil,List.append_nil,
    g.contribution d hc (h.subscript d hc hj)]
  exact sf_ot ((large d).node j)

theorem previous (hj : j+1 < m) (ho : isOT (ρ.o (start k L (j+1))) = true) :
    ρ.o (start k L j) =
      sf (psi (natT j) (add (high L k 1) (ρ.o (start k L (j+1)))) z) := by
  have hl : j < m := by omega
  have g := h.block d.1 hc hl
  have hn : col M (start k L (j+1)) ≠ bump M (start k L j) := by rw [h.head hj,bump];simp
  have hu := Index.noUpgrade (e2_of_col (h.head hj))
  rw [(hc _ (h.root_lt hl)).1,oRhs,h.subscript d hc hl,g.roots,← start_succ,
    if_pos (h.root_lt hj),List.map_append,List.map_singleton,cnt,if_neg hn,if_neg (fun h => hu h.1),
    sumN_snoc,g.contribution d hc (h.subscript d hc hl)]
  rw [sf_ot (isOT_add (high_ot d _ _) ho)]

theorem read {j n : Nat} (he : n+2 = m) (hj : j ≤ n) :
    ρ.o (start k L j) = psi (natT j) (shelf (high L k 1) n) z := by
  rcases hj.eq_or_lt with rfl|hj
  · have ho := (large d).shelf_ot j j
    have hr := h.last d hc he
    rw [h.previous d hc (by omega) (by rw [hr];exact (large d).node _),hr,show add (high L k 1) (psi (natT (j+1)) (high L k 1) z) =
      shelf (high L k 1) j from add_eq_app (isOT_arg ho)]
    exact sf_ot ho
  have hr := read (j:=j+1) he hj
  rw [h.previous d hc (by omega) (by rw [hr];exact (large d).shelf_ot _ _),hr]
  exact (large d).erase hj
termination_by m-j
end Outline
#print axioms Outline.read
end Ytosk.Inverse.Incline

