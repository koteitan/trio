import Inverse.VaultOrbit

/-! # Children of a tag followed by a shifted forest -/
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

open Woods (Ground)

theorem zeros {l r : List T} (ho : isOT (sumN l) = true) (h : ∀ t ∈ r, t = z) :
    sumN (l ++ r) = sumN l := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r t ih =>
    rw [← List.append_assoc,sumN_snoc,ih (fun u hu => h u (by simp [hu])),
      h t (by simp),add_z_right,sf_ot ho]

theorem kids (g : Ground N Q M 1) (h : BandView N (p+1) 2 1 L ρ)
    (hc : col N p = (1,1,1)) (hr : Q.length = p+1+(pieces L).length) :
    children N p = starts (p+1) L ++ (roots M).map (Q.length + ·) := by
  have hs := g.inv
  have h0 (hl : p+1 < Q.length+M.length) : entry N 0 (p+1) = 2 := by
    cases L with
    | nil =>
      have ha : Q.length = p+1 := by simpa [pieces] using hr
      have he := g.at_row (i:=0) (by omega)
      rw [hs.e00,ha,Nat.add_zero] at he
      exact he
    | cons u l => exact (h.hits _ |>.mp (by simp [starts])).2.2
  have h1 (i : Nat) (hl : p < i) (hl' : i < Q.length+M.length) : 2 ≤ entry N 0 i := by
    rcases lt_or_ge i Q.length with he|he
    · exact h.past _ hl (by omega)
    exact g.at_row_pos he hl'
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_append]
    refine ⟨ordered ..,List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _),?_⟩
    intro i hi j hj
    have := (h.hits i).mp hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hj
    omega
  intro i
  rw [Index.children_between (d:=2) (by rw [e0_of_col hc]) (by omega) g.size (fun h => Nat.lt_succ_of_le (g.next h)) h0 h1,
    List.mem_append,h.hits,List.mem_map]
  constructor
  · rintro ⟨hl,hg,hu⟩
    rcases lt_or_ge i Q.length with he|he
    · exact .inl ⟨hl,by omega,hu⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
    have hj : j < M.length := by omega
    rw [g.at_row hj] at hu
    have hz : entry M 0 j = 0 := by omega
    exact .inr ⟨j,mem_roots.mpr ⟨hj,by rw [col_eq_entries,hz,hs.r01 j hz,hs.r12 j (hs.r01 j hz)]⟩,rfl⟩
  rintro (⟨hl,hg,hu⟩|⟨j,hj,rfl⟩)
  · exact ⟨hl,by omega,hu⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  exact ⟨by omega,by omega,by rw [g.at_row hl,e0_of_col he]⟩

#print axioms kids
end Projection
end Ytosk.Inverse.Incline
