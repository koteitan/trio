import Inverse.VaultSlope

/-! # The last marker has no child in the next copy -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r d : Nat} {L : List (Mat × T)} {ρ : Valn}

namespace Panel
variable (b : Panel M k p j L ρ)
include b

theorem at_edge (hl : p+Layers.size k L < M.length) :
    par M 0 (p+Layers.size k L) = some p :=
  b.parent (by unfold Layers.size span;omega) le_rfl hl (b.edge hl)

theorem roots :
    children M p = (List.range (k+1)).map (offset p) ++
      (if p+Layers.size k L < M.length then [p+Layers.size k L] else []) := by
  have hv : offset p k < p+Layers.size k L := by unfold offset Layers.size span;omega
  have hp : p < offset p k := by unfold offset;omega
  have he : children (M.take (offset p k)) p = (List.range k).map (offset p) := by
    rw [b.pre.roots,if_neg (by rw [List.length_take];unfold offset Strip.span;omega),List.append_nil]
  have hh (i : Nat) : i ∈ (List.range k).map (offset p) ↔ i ∈ children M p ∧ i < offset p k := by
    rw [← he,children_take,List.mem_filter,decide_eq_true_eq]
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_append,List.pairwise_map]
    refine ⟨List.pairwise_lt_range.imp fun h => by unfold offset; omega,by split <;> simp,?_⟩
    intro a ha t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    split at ht
    · simp at ht; unfold offset at *; omega
    contradiction
  intro i
  rw [List.range_succ,List.map_append,List.map_singleton,List.mem_append,List.mem_append,
    hh,List.mem_singleton]
  constructor
  · intro h
    by_cases hi : i < offset p k
    · exact .inl (.inl ⟨h,hi⟩)
    obtain ⟨hl,hq⟩ := mem_children_iff.mp h
    have hb := ((par0_spec M).mp hq).2.2
    rcases (le_of_not_gt hi).eq_or_lt with rfl|ht
    · exact .inl (.inr rfl)
    rcases lt_trichotomy i (p+Layers.size k L) with hu|rfl|hu
    · have := hb _ hp ht
      rw [e0_of_col (b.acol le_rfl)] at this
      have := b.view.past i (by unfold span;unfold offset at ht;omega)
        (by unfold Layers.size at hu;omega)
      omega
    · exact .inr (by simp [hl])
    have := hb _ (hp.trans hv) hu
    rw [b.edge (hu.trans hl)] at this
    exact (b.beyond _ hu hl).not_ge this |>.elim
  rintro ((h|rfl)|h)
  · exact h.1
  · exact mem_children_iff.mpr ⟨b.limit le_rfl,b.parent hp hv.le (b.limit le_rfl)
      (by rw [e0_of_col (b.acol le_rfl)];omega)⟩
  split at h
  · rename_i hl; obtain rfl := List.mem_singleton.mp h
    exact mem_children_iff.mpr ⟨hl,b.at_edge hl⟩
  contradiction

theorem last_kids : children M (offset p k) = starts (p+span k) L := by
  have h := b.view
  have he : p+span k = offset p k+1 := by unfold offset span;omega
  have hs : p+span k+(pieces L).length = p+Layers.size k L := by rw [Layers.size,Nat.add_assoc]
  have h0 (hl : offset p k+1 < p+Layers.size k L) : entry M 0 (offset p k+1) = 2+j := by
    rw [← he]
    cases L with
    | nil => simp [pieces] at hs;omega
    | cons => exact ((h.hits _).mp (by simp [starts])).2.2
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (ordered ..)
  intro i
  rw [Index.children_between (d:=2+j) (by rw [e0_of_col (b.acol le_rfl)];omega)
    (by omega) b.len (fun hl => by rw [b.edge hl];omega) h0
    (fun i hi hl => h.past _ (by omega) (by omega)),h.hits]
  omega

theorem first_free : isUpg M (offset p 0) ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨t,ht,hu⟩
  have he : upg M t = some (offset p 0) := by simpa using hu
  obtain ⟨m,hm,hq,_,hc⟩ := upg_spec he
  rw [b.parentA (Nat.zero_le k)] at hq;cases hq
  have hp := par_lt _ _ _ _ hm
  have he' : t < p+Layers.size k L := by
    rcases hc with hc|⟨ha,_⟩
    · unfold offset at hc;omega
    by_contra! h
    have h' : offset p 0 < p+Layers.size k L := by unfold Layers.size span offset;omega
    have := anc0_e0_lt (anc_between ha _ h'.le h) h'.ne
    rw [e0_of_col (b.acol (Nat.zero_le _)),b.edge (h.trans_lt (List.mem_range.mp ht))] at this;omega
  by_cases hl : p+span k ≤ t
  · have := b.view.safe t _ hl (by unfold Layers.size at he';omega) he
    unfold span offset at this;omega
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp.le
  have hr : (q-1)%3 = 2 := by
    by_contra hn
    apply (upg_e12 he).2
    rw [e2_of_col (b.part _ (by omega) (by omega))];simp [hn]
  have hs : (q-1)/3+1 ≤ k := by unfold span at hl;omega
  rw [show p+q = offset p ((q-1)/3)+2 by unfold offset;omega,b.upgradeD hs] at he
  have := Option.some.inj he;unfold offset at this;omega

end Panel
#print axioms Panel.first_free
#print axioms Panel.roots
end Ytosk.Inverse.Incline

