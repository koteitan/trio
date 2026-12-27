import Inverse.VaultJointSteps

/-! # Computing the argument before an upgraded diagonal -/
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

namespace Cap
open Free.Cap (limit advance seq)
variable (ha : Atomic P) (he : N = P ++ tile L ++ [(2,1,0)]) (hn : standard N)
  (ho : isOT (Free.wrap (initial P N) (unit L) (Om one)) = true)

structure View (N P : Mat) (L : Segment) (ρ : Valn) : Prop where
  atomic : Atomic N
  side : Side N P
  parse : Index.Tag N 0 P.length 0 L ρ [(P++tile L).length]
  roots : list N 0 P.length N.length = [P.length]
  link : par N 1 (P++tile L).length = some 0

include d ha he
theorem view (hc : Cons N ρ) (h₀ : col N 0 = (0,0,0)) : View N P L ρ := by
  let r := (P++tile L).length
  have hp := List.length_pos_iff.mpr ha.1
  have hu : P.length < r := by unfold r;rw [Free.size];omega
  have hl : r+1 = N.length := by rw [he,List.length_append];rfl
  have ht : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ [(2,1,0)]) 0
  have he' : col N r = (2,1,0) := by rw [he];exact Blocks.col_right _ [(2,1,0)] 0
  have hv : BandView N (P.length+1) 2 1 L ρ :=
    Index.band_after (P:=P) (j:=0) (L:=L) (Q:=[(2,1,0)]) he d.1 hc (fun _ => rfl)
  have hx (i : Nat) (hi : P.length < i) (hi' : i < N.length) : 2 ≤ entry N 0 i := by
    rcases (show i ≤ r by omega).eq_or_lt with rfl|hf
    · exact (e0_of_col he').symm.le
    exact hv.past _ hi (hf.trans_eq (Free.size P L))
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
    have hh := Index.tag_kids (j:=0) hv ht (Free.size P L) (by omega : r ≤ N.length) le_rfl
      (fun h => (lt_irrefl _ h).elim) (fun _ => e0_of_col he') (by intros;omega)
    rw [if_pos (by omega : r < N.length)] at hh
    exact hh
  have hb : Side N P := by
    refine ⟨hat,hp,by omega,?_,?_⟩
    · have hh : N = P ++ [(1,1,1)] ++ (pieces L ++ [(2,1,0)]) := by rw [he,Vault.Tags.tile_eq];simp
      rw [hh,show P.length+1 = (P ++ [(1,1,1)]).length by simp,List.take_left]
    intro i j hi hi' hij
    have := upg_succ_lt hij
    rcases hi.eq_or_lt with rfl|hi
    · exact ((upg_e12 hij).2 (e2_of_col ht)).elim
    exact hv.safe i j hi ((show i < r by omega).trans_eq (Free.size P L)) hij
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


include hn ho
theorem link : Knows P L (initial P N) ∧ evaluate N = Free.wrap (initial P N) (unit L) (Om one) := by
  let r := (P++tile L).length
  let ρ := valuation N
  have hc : Cons N ρ := consistent hn.1 hn.2
  have h₀ : col N 0 = (0,0,0) := Principal.head (⟨N,hn⟩ : trio.State)
  have f := view d ha he hc h₀
  have hl : r+1 = N.length := by rw [he,List.length_append];rfl
  have ht : col N r = (2,1,0) := by rw [he];exact Blocks.col_right _ [(2,1,0)] 0
  have hv : ρ.v 0 = z := by
    rw [(hc _ (List.length_pos_iff.mpr f.atomic.1)).2,vRhs,e1_of_col h₀,if_pos rfl]
  have hx : cnt N ρ P.length r = Om one := by
    have hne : col N r ≠ bump N P.length := by rw [ht,bump];simp
    rw [cnt,if_neg hne,if_neg (fun h => Index.noUpgrade (e2_of_col ht) h.1)]
    rw [(hc _ (by omega : r < N.length)).1,oRhs,(hc _ (by omega : r < N.length)).2,vRhs,
      e1_of_col ht,e2_of_col ht,if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl,upg,
      if_pos (.inr (.inr hl)),show par N 1 r = some 0 from f.link,vOpt,hv,children_last_nil hl]
    rfl
  have hu := subscript d f.parse hc hv
  have hi := isOT_app_right (isOT_arg ho)
  have hy : ρ.o P.length = psi (unit L) (Om one) z := by
    rw [(hc _ f.parse.lt).1,oRhs,hu,f.parse.kids,List.map_append,
      Layers.zero_prefix f.parse.zeros,List.map_singleton,hx,sumN_single (isOT_arg hi)]
    exact sf_ot hi
  have htop : topped N P.length = false := by rw [topped,f.parse.kids];simp [-List.length_append,show col N (P++tile L).length = _ from ht,bump]
  have hne : col N P.length ≠ bump N 0 := by rw [f.parse.atCol,bump,e1_of_col h₀];simp
  have hp : N.take P.length = P := by rw [he,List.append_assoc,List.take_left]
  refine ⟨⟨N,f.side,hn,hu,rfl⟩,?_⟩
  apply evaluate_of f.atomic hn ho
  rw [Snoc.arg,Free.children_split hp,List.map_append,f.roots,List.map_singleton,
    cnt,if_neg hne,if_neg (by simp [htop]),
    show (valuation N).o P.length = _ from hy,sumN_snoc]
  exact (congrArg sf (add_eq_app (isOT_arg ho))).trans (sf_ot (isOT_arg ho))


#print axioms link
end Cap
end Joint
end Projection
end Ytosk.Inverse.Incline
