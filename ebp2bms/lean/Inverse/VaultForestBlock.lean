import Inverse.VaultForestRead

/-! # One summand in a horizontal sequence with nonempty payloads -/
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

def block (L : Segment) (M : Mat) := tile L ++ liftBy 2 M
def row (L : Segment) (M : Mat) (n : Nat) := (List.range n).flatMap (fun _ => block L M)

theorem row_succ (L : Segment) (M : Mat) (n : Nat) :
    row L M (n+1) = block L M ++ row L M n := by
  rw [row,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map];rfl

theorem floor (h : Placed k L) (hs : standard (Horizontal.matrix k L)) (ht : Tree M x) :
    Badge.Floor 2 (pieces L ++ liftBy 2 M) :=
  Canopy.floor_app (Horizontal.floor h hs) (Deep.ground ht 2).shape.lower

theorem single (he : N = P ++ block L M ++ row L M n) (h : Placed k L) (ht : Tree M x)
    (hm : M ≠ []) (hc : Cons N ρ) (ha : Atomic N) (hp : 0 < P.length)
    (h₀ : col N 0 = (0,0,0)) (hv : ρ.v 0 = z) (ho : isOT (psi (unit L) x z) = true) :
    ρ.v P.length = unit L ∧ cnt N ρ 0 P.length = psi (unit L) x z ∧
    list N 0 P.length N.length = P.length :: list N 0 (P++block L M).length N.length := by
  let Q := P ++ tile L
  have hr : Q.length = P.length+1+(pieces L).length := by simp [Q,Vault.Tags.tile_eq];omega
  have eq : N = Q ++ liftBy 2 M ++ row L M n := by rw [he,block,← List.append_assoc]
  have hh : Q.length+M.length = (Q ++ liftBy 2 M).length := by simp [lift_length]
  have hg : Woods.Ground N Q M 1 := by
    refine ⟨by rw [eq,hh];simp,?_,by omega,Tower.inv ht,?_⟩
    · rw [eq,hh,List.take_left,slice_shift,lift_shift]
    intro hh'
    rw [eq,hh,show entry (Q ++ liftBy 2 M ++ row L M n) 0 (Q ++ liftBy 2 M).length =
      entry (row L M n) 0 0 from Blocks.ent_right _ _ 0 0]
    cases n with
    | zero => rw [eq,hh,show row L M 0 = [] from rfl,List.append_nil] at hh';omega
    | succ n => rw [row_succ];exact le_rfl
  have h₂ : entry (liftBy 2 M ++ row L M n) 0 0 = 2 := by
    have hj := hg.at_row (List.length_pos_iff.mpr hm)
    rw [eq,List.append_assoc,Blocks.ent_right,hg.inv.e00] at hj;exact hj
  have hb := Index.band_after (P:=P) (j:=0) (L:=L) (Q:=liftBy 2 M ++ row L M n)
    (eq.trans (List.append_assoc ..)) h.1 hc (fun _ => h₂)
  have h₁ : P.length < (P++block L M).length := by simp [block,Vault.Tags.tile_eq]
  have hl : P.length < N.length := h₁.trans_le (by rw [he];simp)
  have hq : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (block L M ++ row L M n) 0
  have hpar : par N 0 P.length = some 0 :=
    (par0_spec _).mpr ⟨hp,by rw [e0_of_col hq,e0_of_col h₀];decide,
      fun i hi hi' => by rw [e0_of_col hq];exact ha.2 i hi (hi'.trans hl)⟩
  have hu : par N 1 P.length = some 0 := by
    rw [par,hpar,climb,if_pos (by rw [e1_of_col h₀,e1_of_col hq];decide)]
  obtain ⟨h₃,h₄⟩ := forest h hg hb hq hr ht hm hc h₀ hv hu ho
  refine ⟨h₃,h₄,?_⟩
  apply eq_of_sorted_mem _ _ (sorted ..)
  · rw [List.pairwise_cons]
    exact ⟨fun i hi => h₁.trans_le (mem.mp hi).2.1,sorted ..⟩
  intro i
  rw [mem,List.mem_cons,mem]
  constructor
  · rintro ⟨⟨hi,ht⟩,hx,_⟩
    rcases hx.eq_or_lt with rfl|hx
    · exact .inl rfl
    refine .inr ⟨⟨hi,ht⟩,?_,hi⟩
    by_contra! hi'
    rw [block,← List.append_assoc,← hh] at hi'
    have hu : 2 ≤ entry N 0 i := by
      rcases lt_or_ge i Q.length with hj|hj
      · exact hb.past i hx (by omega)
      exact hg.at_row_pos hj hi'
    have hs := ((par0_spec _).mp ht).2.2 _ hp hx
    rw [e0_of_col hq] at hs;omega
  rintro (rfl|⟨h,hh,hi⟩)
  · exact ⟨⟨hl,hpar⟩,le_rfl,hl⟩
  exact ⟨h,h₁.le.trans hh,hi⟩

#print axioms single
end Projection
end Ytosk.Inverse.Incline
