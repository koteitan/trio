import Inverse.WeakLimit

/-! # The first (110) above an interval boundary -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open Low (limit lastArg ceiling part)
open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Cap
open Copies (Prefix)
variable {R N : Mat}

def Clean (P : Mat) := ∀ Q, Q ≠ [] → TRIO.seqlex Q P → ¬ TRIO.seqlex P (limit Q)

theorem next (hs : standard P) (h : Clean P) (hi : i < P.length)
    (hc : col P i = (1,1,0)) :
    i+1 < P.length ∧ 2 ≤ entry P 0 (i+1) ∧ 1 ≤ entry P 1 (i+1) := by
  have he := (Sibling.extend hs rfl hi hc).1
  have hp : 0 < i := by
    by_contra! hn
    have hh := ((sInvX_std' hs.1).resolve_left hs.2).e00
    have he' := e0_of_col hc
    rw [show i = 0 by omega,hh] at he';contradiction
  have hq := h (P.take i) (List.length_pos_iff.mp (by rw [List.length_take];omega)) (by
    have he' : P = P.take i ++ P.drop i := (List.take_append_drop _ _).symm
    conv_rhs => rw [he']
    exact TRIO.seqlex_prefix (List.length_pos_iff.mp (by rw [List.length_drop];omega)) _)
  have hu : i+1 < P.length := by
    by_contra! hn
    have hh : P = diag (P.take i) := by
      rw [show i+1 = P.length by omega,List.take_length] at he
      exact he
    apply hq
    unfold Low.limit
    conv_lhs => rw [hh]
    exact TRIO.seqlex_prefix (by decide) _
  have hh : P = diag (P.take i) ++ col P (i+1)::P.drop (i+2) := by
    have h' := (Sibling.extend hs he hu rfl).1
    have h'' := List.take_append_drop (i+2) P
    rw [h',List.append_assoc,List.singleton_append] at h''
    exact h''.symm
  have hn : ¬ TRIO.collt (col P (i+1)) (2,1,0) := by
    intro he'
    apply hq
    conv_lhs => rw [hh]
    rw [Low.limit,TRIO.seqlex_append_cancel];exact .inl he'
  simp only [col_eq_entries,TRIO.collt] at hn
  have hl : 2 ≤ entry P 0 (i+1) := by omega
  have hp : par P 0 (i+1) = some i := by
    rw [par0_spec,e0_of_col hc]
    exact ⟨by omega,by omega,by intros;omega⟩
  have hm := ((sInvX_std' hs.1).resolve_left hs.2).r0p _ _ hp
  rw [e0_of_col hc] at hm
  exact ⟨hu,hl,by omega⟩

theorem good (hs : standard N) (h : Prefix P [(1,1,0)] N)
    (hi : P.length+1 < N.length) (hl : 2 ≤ entry N 0 (P.length+1))
    (hh : 1 ≤ entry N 1 (P.length+1)) : standard (limit P) := by
  have h0 : par N 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col h.start]
    exact ⟨by omega,by omega,by intros;omega⟩
  have he := ((sInvX_std' hs.1).resolve_left hs.2).r0p _ _ h0
  rw [e0_of_col h.start] at he
  have hc : col N (P.length+1) = (2,entry N 1 (P.length+1),entry N 2 (P.length+1)) := by
    rw [col_eq_entries];congr 1
  have ht := (Sibling.extend hs (show N.take (P.length+1) = diag P from h.eq) hi hc).2
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) ht) hh

theorem copied (hl : r+L+1 = M.length) (hh : Anc0 M r (r+L))
    (hs : standard (TRIO.gexp M r L d e n)) (hm : standard P)
    (h : Prefix P [(1,1,0)] (TRIO.gexp M r L d e n))
    (hL : 0 < L) (hx : r+L ≤ P.length) (hz : entry M 0 0 = 0)
    (hc : Clean P) : standard (limit P) := by
  let N := TRIO.gexp M r L d e n
  have hi : P.length < (TRIO.gexp M r L d e n).length := h.bound
  rw [TRIO.gexp_length hl] at hi
  let u := P.length-r
  let k := u/L
  let q := u%L
  have he : P.length = r+(k*L+q) := by
    unfold k q
    rw [Nat.mul_comm,Nat.div_add_mod];unfold u;omega
  have hk : k < n := (Nat.div_lt_iff_lt_mul hL).mpr (by unfold u;omega)
  have hk1 : 0 < k := Nat.div_pos (by unfold u;omega) hL
  have hq : q < L := Nat.mod_lt _ hL
  have hd := e0_of_col h.start
  rw [he,entry0_gexp_mir hl hk hq] at hd
  have hq0 : q = 0 := by
    by_contra hn
    have hb := h.pos (i := r+(k*L+0)) (by have := Nat.mul_pos hk1 hL;omega) (by omega)
    rw [entry0_gexp_mir hl hk hL,Nat.add_zero] at hb
    have := anc0_e0_lt (anc_between hh (r+q) (by omega) (by omega)) (by omega)
    omega
  rw [hq0,Nat.add_zero] at he hd
  have hn : 1 < L ∧ 0 < entry M 1 (r+1) := by
    by_cases hr : r = 0
    · rw [hr,hz,Nat.zero_add] at hd
      have hk' : k = 1 ∧ d = 1 := by simpa using hd
      rw [hr,hk'.1,one_mul,Nat.zero_add] at he
      have hlen := h.large.length
      have ht : 1 < P.length := by omega
      have hi' := (sInvX_std' hm.1).resolve_left hm.2
      have hp : par P 0 1 = some 0 := by
        rw [par0_spec,hi'.e00]
        exact ⟨by decide,h.large.atomic.2 _ (by decide) ht,by intros;omega⟩
      have ha := hi'.r0p _ _ hp
      rw [hi'.e00] at ha
      have hb : 0 < entry P 1 1 := by
        by_contra! ho
        have ho' := Nat.eq_zero_of_le_zero ho
        apply h.large.free _ ht
        rw [col_eq_entries,ha,ho',hi'.r12 _ ho']
      have hv := h.left ht
      rw [← col_take _ (by omega : 1 < r+L),gexp_take_x hl (by omega),col_take _ (by omega : 1 < r+L)] at hv
      rw [hr,Nat.zero_add,show entry M 1 1 = entry P 1 1 from congrArg (fun c => c.2.1) hv]
      exact ⟨by omega,hb⟩
    have hr' : r < P.length := by omega
    have hv := h.left hr'
    rw [← col_take _ (by omega : r < r+L),gexp_take_x hl (by omega),col_take _ (by omega : r < r+L)] at hv
    have hb := h.large.free _ hr'
    have hg := h.large.atomic.2 r (by omega) hr'
    have hstart := h.start
    rw [he,show r+k*L = r+(k*L+0) by omega,col,TRIO.gexp_getD_mir hl hk hL] at hstart
    simp only [Nat.add_zero,Prod.mk.injEq,← entry_eq,
      if_pos (TRIO.le1_refl (by omega : r < M.length))] at hstart
    have h0 : entry M 0 r = entry P 0 r := congrArg Prod.fst hv
    have h1 : entry M 1 r = entry P 1 r := congrArg (fun c => c.2.1) hv
    have h2 : entry M 2 r = entry P 2 r := congrArg (fun c => c.2.2) hv
    have hd0 : d = 0 := by
      by_contra hn;have := Nat.mul_pos hk1 (Nat.pos_of_ne_zero hn);omega
    have he0 : e = 0 := by
      by_contra hn
      have := Nat.mul_pos hk1 (Nat.pos_of_ne_zero hn)
      apply hb;rw [col_eq_entries];simp only [Prod.mk.injEq];omega
    subst d e
    let j := k-1
    have hj : j < n := by omega
    have hj' : r+j*L+L = P.length := by
      rw [he,show k*L = j*L+L by rw [← Nat.succ_mul,show j.succ = k by omega],Nat.add_assoc]
    have ht : col P (r+j*L) = (1,1,0) := by
      rw [← h.left (by omega : r+j*L < P.length),show r+j*L = r+(j*L+0) by omega,
        col,TRIO.gexp_getD_mir hl hj hL]
      simp only [Nat.mul_zero,Nat.add_zero,ite_self,Prod.mk.injEq,← entry_eq] at hstart ⊢
      exact hstart
    obtain ⟨ht',_,hg'⟩ := next hm hc (by omega) ht
    rw [← show entry N 1 (r+j*L+1) = entry P 1 (r+j*L+1) from
      congrArg (fun c => c.2.1) (h.left ht')] at hg'
    unfold N entry at hg'
    rw [Nat.add_assoc,TRIO.gexp_getD_mir hl hj (by omega : 1 < L)] at hg'
    simp only [Nat.mul_zero,ite_self,Nat.add_zero,← entry_eq] at hg'
    exact ⟨by omega,hg'⟩
  apply good hs h
  · rw [TRIO.gexp_length hl]
    have := Nat.mul_le_mul_right L hk
    rw [Nat.succ_mul] at this
    omega
  · rw [he,Nat.add_assoc,entry0_gexp_mir hl hk hn.1]
    have := anc0_e0_lt (anc_between hh (r+1) (by omega) (by omega)) (by omega)
    omega
  rw [he,Nat.add_assoc,entry,TRIO.gexp_getD_mir hl hk hn.1]
  change 1 ≤ entry M 1 (r+1) + _
  exact Nat.le_add_right_of_le hn.2


theorem standard_limit (hs : standard P) (hp : Fixed.Large P) (hc : Clean P) :
    standard (limit P) := by
  have hd : standard (diag P) := Epsilon.diag_std ⟨⟨P,hs⟩,hp.atomic⟩ hp.free
  have he : Prefix P [(1,1,0)] (diag P) :=
    ⟨hp,Finite.block_ok 0,by rw [← List.length_append];exact List.take_length⟩
  apply he.first hd.1
  intro N r L d e n hl hh ht h hL hx _ hz
  change r+L < P.length+1 at hx
  exact copied hl hh ht hs h hL (by omega) hz hc

#print axioms standard_limit
end Cap
end Ytosk.Inverse.Weak
