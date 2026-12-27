import Inverse.VaultForest

/-! # Reading all the roots after the marked children -/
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

include d
theorem forest (g : Woods.Ground N Q M 1) (h : BandView N (p+1) 2 1 L ρ)
    (hp : col N p = (1,1,1)) (hr : Q.length = p+1+(pieces L).length)
    (ht : Tree M x) (hm : M ≠ []) (hc : Cons N ρ)
    (h₀ : col N 0 = (0,0,0)) (hv : ρ.v 0 = z) (ha : par N 1 p = some 0)
    (ho : isOT (psi (unit L) x z) = true) :
    ρ.v p = unit L ∧ cnt N ρ 0 p = psi (unit L) x z := by
  have hs := g.size
  have hl : p < N.length := by omega
  have hk := kids g h hp hr
  have hb (i : Nat) (hi : i ∈ starts (p+1) L) : col N i = bump N p := by
    rw [h.cols _ hi,bump,e0_of_col hp,e1_of_col hp]
  have hn (j : Nat) (hj : j ∈ roots M) : col N (Q.length+j) ≠ bump N p := by
    intro he
    have := g.clean hj
    rw [e2_of_col he] at this; contradiction
  have he : ρ.v p = unit L := by
    rw [(hc _ hl).2,vRhs,e1_of_col hp,e2_of_col hp,if_neg (Nat.succ_ne_zero _),
      if_neg one_ne_zero,ha,vOpt,hv,hk,List.map_append,add_z_left]
    have hh : (starts (p+1) L).map (bumpTerm N ρ p) = (L.map Prod.snd).map omega := by
      rw [← h.sums,List.map_map]
      exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (hb i hi)];rfl
    rw [hh,← List.cons_append,zeros d.arg_small.1.ot]
    · exact sf_ot (Layers.single d).1
    intro t ht'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [bumpTerm,if_neg (hn j hj)]
  refine ⟨he,?_⟩
  have hno : col N p ≠ bump N 0 := by rw [hp,bump,e1_of_col h₀];simp
  have htop : topped N p = false := by
    have hne : roots M ≠ [] := by
      have : 0 ∈ roots M := mem_roots.mpr ⟨List.length_pos_iff.mpr hm,by
        rw [col_eq_entries,g.inv.e00,g.inv.r01 _ g.inv.e00,g.inv.r12 _ (g.inv.r01 _ g.inv.e00)]⟩
      exact List.ne_nil_of_mem this
    obtain ⟨l,hl'⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hne)
    have hh := hn _ (List.getLast_mem hne)
    rw [topped,hk,hl',List.map_append,List.map_singleton,← List.append_assoc]
    simp [hh]
  have hz : ∀ u ∈ (starts (p+1) L).map (cnt N ρ p), u = z := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    rw [cnt,if_pos (hb i hi)]
  have ht' : ((roots M).map (Q.length + ·)).map (cnt N ρ p) = summands x := by
    rw [← g.values ht hc,List.map_map,List.map_map]
    exact List.map_congr_left fun j hj => Lift.clean (g.clean hj)
  rw [cnt,if_neg hno,if_neg (by simp [htop]),(hc _ hl).1,oRhs,he,hk,List.map_append,
    Layers.zero_prefix hz,ht',Mountain.total ht.data.2.2.ot]
  exact sf_ot ho

#print axioms forest
end Projection
end Ytosk.Inverse.Incline
