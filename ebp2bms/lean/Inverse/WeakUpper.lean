import Inverse.WeakReplay

/-! # Standard extensions by (110)(220) and (110)(221) -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Upper
open Copies (Prefix)
variable {R N : Mat} {m k : Nat}

def limit (m : Nat) (P : Mat) := diag P ++ [(2,2,m)]

def Clean (m : Nat) (P : Mat) :=
  ∀ Q, Q ≠ [] → TRIO.seqlex Q P → ¬ TRIO.seqlex P (limit m Q)

theorem Clean.low (h : Clean m P) : Cap.Clean P := by
  intro Q hn hl he
  apply h Q hn hl
  apply TRIO.seqlex_trans he
  rw [limit,Low.limit,TRIO.seqlex_append_cancel]
  exact .inl (by simp [TRIO.collt])

theorem next (hs : standard P) (h : Clean m P) (hi : i < P.length)
    (hc : col P i = (1,1,0)) :
    i+1 < P.length ∧ entry P 1 (i+1) = 2 ∧ m ≤ entry P 2 (i+1) := by
  obtain ⟨hu,hl,_⟩ := Cap.next hs h.low hi hc
  have he := (Sibling.extend hs rfl hi hc).1
  have hv := (sInvX_std' hs.1).resolve_left hs.2
  have hp : 0 < i := by
    by_contra! hn
    have he' := e0_of_col hc
    rw [show i = 0 by omega,hv.e00] at he';contradiction
  have hq := h (P.take i) (List.length_pos_iff.mp (by rw [List.length_take];omega)) (by
    have he' : P = P.take i ++ P.drop i := (List.take_append_drop _ _).symm
    conv_rhs => rw [he']
    exact TRIO.seqlex_prefix (List.length_pos_iff.mp (by rw [List.length_drop];omega)) _)
  have hh : P = diag (P.take i) ++ col P (i+1)::P.drop (i+2) := by
    have h' := (Sibling.extend hs he hu rfl).1
    have h'' := List.take_append_drop (i+2) P
    rw [h',List.append_assoc,List.singleton_append] at h''
    exact h''.symm
  have hn : ¬ TRIO.collt (col P (i+1)) (2,2,m) := by
    intro he'
    apply hq
    conv_lhs => rw [hh]
    rw [limit,TRIO.seqlex_append_cancel];exact .inl he'
  have ht : par P 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hc]
    exact ⟨by omega,by omega,by intros;omega⟩
  have hm := hv.r0p _ _ ht
  have hb := hv.r1s _ _ ht
  rw [e0_of_col hc] at hm
  rw [e1_of_col hc] at hb
  simp only [col_eq_entries,TRIO.collt] at hn
  exact ⟨hu,by omega,by omega⟩


theorem pair (hs : standard P) (h : Clean m P) (hi : i < P.length)
    (hc : col P i = (1,1,0)) :
    i+1 < P.length ∧ ∃ k, m ≤ k ∧ col P (i+1) = (2,2,k) := by
  obtain ⟨hu,h1,h2⟩ := next hs h hi hc
  have hl := (Cap.next hs h.low hi hc).2.1
  have hv := (sInvX_std' hs.1).resolve_left hs.2
  have hp : par P 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hc]
    exact ⟨by omega,by omega,by intros;omega⟩
  have he := hv.r0p _ _ hp
  rw [e0_of_col hc] at he
  exact ⟨hu,_,h2,by rw [col_eq_entries,he,h1]⟩

theorem standard_limit (hs : standard P) (hp : Fixed.Large P) (hc : Clean m P)
    (hf : col P 1 = (1,1,1)) (hmk : m ≤ 1) : standard (limit m P) := by
  obtain ⟨N,hn,he,hr⟩ := Replay.source hs hp hf
  have hh : P.length+1 < N.length ∧ ∃ k, m ≤ k ∧ col N (P.length+1) = (2,2,k) := by
    rcases hr with ⟨hl,hv,_⟩|⟨j,_,hj,hl,hv⟩
    · exact ⟨by have := hp.length;omega,1,hmk,hv⟩
    have h0 := hv 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : P.length < P.length+1),
      he,lastcol] at h0
    obtain ⟨hu,k,hk,hg⟩ := pair hs hc hj h0.symm
    exact ⟨by omega,k,hk,(hv 1 (by omega)).trans hg⟩
  obtain ⟨hi,k,hk,ht⟩ := hh
  have hs' := (Sibling.extend hn he hi ht).2
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact Index.LinkFirst.erase_mark (by decide) hs'
  have := ((sInvX_std' hn.1).resolve_left hn.2).z2 (P.length+1)
  rw [e2_of_col ht] at this
  rw [show m = k by omega]
  exact hs'

#print axioms standard_limit
end Upper
end Ytosk.Inverse.Weak
