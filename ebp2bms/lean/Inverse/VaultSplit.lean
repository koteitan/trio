import Inverse.VaultInitial

/-! # Separating the initial contribution from the later children at the root -/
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

def base (k : Nat) := Mlen (span k-1)

theorem size_base (k : Nat) : (base k).length = span k-1 := Mlen_length

theorem split (k : Nat) (L : Segment) : Groups.chain k L = base k ++ tile L := by
  rw [Groups.chain,Gaps.stem_eq,Vault.Tags.tile_eq]
  have he : (Snoc.first k).1 = base k := by
    change expand SRO k = _
    rw [expand_SRO_eq,base,show span k-1 = 1+3*k by unfold span;omega]
  rw [he,List.append_assoc];rfl

theorem start_at (ha : Atomic M) (he : M = Groups.chain k L ++ Q) : Initial M k := by
  have hb := Layers.stem_size k
  refine ⟨ha,?_,?_⟩
  · rw [he,Groups.chain,List.length_append,List.length_append,hb];omega
  rw [he,Groups.chain,List.append_assoc,← hb,List.take_left,hb,Groups.stem,
    show width k-1 = span k by unfold width span;omega]

theorem Initial.split_children (h : Initial M k) :
    Ytosk.children M 0 = Ytosk.children (base k) 0 ++ list M 0 (span k-1) M.length := by
  have he : M.take (span k-1) = base k := by
    rw [← Nat.min_eq_left (show span k-1 ≤ span k by omega),← List.take_take,h.pre,
      Mlen_take (by omega),base]
  rw [← he,children_take]
  apply eq_of_sorted_mem _ _ (children_sorted ..)
  · rw [List.pairwise_append]
    refine ⟨(children_sorted ..).filter _,sorted ..,?_⟩
    intro i hi j hj
    exact (of_decide_eq_true (List.mem_filter.mp hi).2 : i < span k-1).trans_le (mem.mp hj).2.1
  intro i
  rw [List.mem_append,List.mem_filter,mem,mem_children_iff,decide_eq_true_eq]
  exact ⟨fun h => (lt_or_ge i (span k-1)).imp (fun a => ⟨h,a⟩) (fun a => ⟨h,a,h.1⟩),
    fun h => h.elim And.left And.left⟩

theorem subscript (d : Placed k L) {tail : List Nat} (h : Index.Tag M 0 p 0 L ρ tail)
    (hc : Cons M ρ) (hv : ρ.v 0 = z) : ρ.v p = unit L := by
  rw [(hc _ h.lt).2,vRhs,e1_of_col h.atCol,e2_of_col h.atCol,if_neg (Nat.succ_ne_zero _),
    if_neg one_ne_zero,h.parent,vOpt,hv,h.kids,List.map_append,add_z_left]
  have hh : (starts (p+1) L).map (bumpTerm M ρ p) = (L.map Prod.snd).map omega := by
    rw [← h.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (h.bump hi)];rfl
  rw [hh,← List.cons_append]
  have he : sumN ((one :: (L.map Prod.snd).map omega) ++ tail.map (bumpTerm M ρ p)) = arg L := by
    rcases h.extra with he|⟨r,he,hz⟩
    · rw [he,List.map_nil,List.append_nil];rfl
    have hn : col M r ≠ Ytosk.bump M p := fun h => by
      rw [e2_of_col h] at hz;contradiction
    rw [he,List.map_singleton,bumpTerm,if_neg hn,sumN_snoc,add_z_right]
    exact sf_ot d.arg_small.1.ot
  rw [he]
  exact sf_ot (Layers.single d).1

theorem Initial.head (h : Initial M k) :
    col M 0 = (0,0,0) := by rw [h.col' (by unfold span;omega),Mlen_col (by unfold span;omega)];rfl

theorem Initial.leading (h : Initial M k) (d : Placed k L) (hk : 0 < k)
    (hc : Cons M ρ) (hv : ρ.v (span k-1) = unit L) :
    sumN ((Ytosk.children (base k) 0).map (cnt M ρ 0)) = high L k 1 := by
  rw [high,at_one]
  exact h.contribution (d.arg_small.1.outer d.arg_small.2) hk hc hv

theorem evaluate_of (ha : Atomic M) (hs : standard M) (ho : isOT (psi z x z) = true)
    (he : Snoc.arg M = x) : evaluate M = psi z x z := by
  rw [Weak.eval_atomic ha hs.1 hs.2,he,← sp_eq_spArg,sp_fold x z ho];rfl

#print axioms Initial.leading
#print axioms Initial.split_children
end Ytosk.Inverse.Incline

