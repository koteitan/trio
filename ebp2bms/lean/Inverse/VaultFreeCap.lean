import Inverse.VaultEmbed

/-! # A diagonal over an arbitrary prefix with no incoming upgrade -/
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

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

namespace Cap
variable (hq : quiet P) (ha : Atomic P)
  (he : N = P ++ tile L ++ [(2,1,0)]) (hn : standard N)
  (ho : isOT (wrap (Snoc.arg P) (unit L) (Om one)) = true)

structure View (N P : Mat) (L : Segment) (ρ : Valn) : Prop where
  atomic : Atomic N
  boundary : Boundary N P.length
  parse : Index.Tag N 0 P.length 0 L ρ [(P++tile L).length]
  roots : list N 0 P.length N.length = [P.length]
  link : par N 1 (P++tile L).length = some 0

include d hq ha he
theorem view (hc : Cons N ρ) (h₀ : col N 0 = (0,0,0)) : View N P L ρ := by
  let r := (P++tile L).length
  have hp := List.length_pos_iff.mpr ha.1
  have hu : P.length < r := by unfold r;rw [size];omega
  have hl : r+1 = N.length := by rw [he,List.length_append];rfl
  have ht : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ [(2,1,0)]) 0
  have he' : col N r = (2,1,0) := by rw [he];exact Blocks.col_right _ [(2,1,0)] 0
  have hv : BandView N (P.length+1) 2 1 L ρ :=
    Index.band_after (P:=P) (j:=0) (L:=L) (Q:=[(2,1,0)]) he d.1 hc (fun _ => rfl)
  have hx (i : Nat) (hi : P.length < i) (hi' : i < N.length) : 2 ≤ entry N 0 i := by
    rcases (show i ≤ r by omega).eq_or_lt with rfl|hf
    · exact (e0_of_col he').symm.le
    exact hv.past _ hi (hf.trans_eq (size P L))
  have hat : Atomic N := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rcases lt_trichotomy i P.length with hj|rfl|hj
    · rw [he,List.append_assoc,← entry_take _ _ hj,List.take_left];exact ha.2 _ hi hj
    · exact (e0_of_col ht).symm.le
    exact (by decide : 0 < 2).trans_le (hx i hj hi')
  have hpar : par N 0 P.length = some 0 :=
    (par0_spec _).mpr ⟨hp,by rw [e0_of_col ht,e0_of_col h₀];decide,
      fun i hi hi' => by rw [e0_of_col ht];exact hat.2 i hi (by omega)⟩
  have htag : Index.Tag N 0 P.length 0 L ρ [r] := by
    refine ⟨by omega,ht,?_,hv,?_,.inr ⟨_,rfl,e2_of_col he'⟩⟩
    · rw [par,hpar,climb,if_pos (by rw [e1_of_col h₀,e1_of_col ht];decide)]
    have hh := Index.tag_kids (j:=0) hv ht (size P L) (by omega : r ≤ N.length) le_rfl
      (fun h => (lt_irrefl _ h).elim) (fun _ => e0_of_col he') (by intros;omega)
    rw [if_pos (by omega : r < N.length)] at hh
    exact hh
  have hb : Boundary N P.length := by
    refine ⟨hp,by omega,?_,?_,?_⟩
    · have hh : N = P ++ [(1,1,1)] ++ (pieces L ++ [(2,1,0)]) := by rw [he,Vault.Tags.tile_eq];simp
      rw [← upg_take N (by simp;omega : P.length-1+1 < (P ++ [(1,1,1)]).length),hh,List.take_left]
      exact hq
    · intro i j hi hi' hij
      have := upg_succ_lt hij
      rcases hi.eq_or_lt with rfl|hi
      · exact ((upg_e12 hij).2 (e2_of_col ht)).elim
      exact le_trans (Nat.le_succ _) (hv.safe i j hi ((show i < r by omega).trans_eq (size P L)) hij)
    intro j i hj hl' he''
    obtain ⟨h1,h2,h3⟩ := (par0_spec _).mp he''
    by_cases hi : 0 < i
    · right
      by_contra! hi'
      have := hat.2 i hi (by omega)
      have hk := e0_of_col ht
      rcases hj.eq_or_lt with rfl|hj
      · omega
      have := h3 _ hi' hj;omega
    exact .inl (by omega)
  refine ⟨hat,hb,htag,?_,?_⟩
  · apply eq_of_sorted_mem _ _ (sorted ..) (by simp)
    intro i
    rw [mem,List.mem_singleton]
    refine ⟨fun ⟨⟨hi,h⟩,h',_⟩ => ?_,by rintro rfl;exact ⟨⟨by omega,hpar⟩,le_rfl,by omega⟩⟩
    by_contra! hne
    have hh := ((par0_spec _).mp h).2.2 _ hp (by omega)
    rw [e0_of_col ht] at hh
    have := hx i (by omega) hi;omega
  have hp' := (mem_children_iff.mp (show r ∈ children N P.length by rw [htag.kids];simp)).2
  have hr : r+1 = (r-1)+1+1 := by omega
  change par N 1 r = some 0
  rw [par,hp',hr,climb,if_neg (by rw [e1_of_col ht,e1_of_col he'];decide),hpar,
    climb,if_pos (by rw [e1_of_col h₀,e1_of_col he'];decide)]

#print axioms view
end Cap
end Free
end Projection
end Ytosk.Inverse.Incline
