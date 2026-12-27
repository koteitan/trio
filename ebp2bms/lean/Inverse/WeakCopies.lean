import Inverse.WeakCore
import Inverse.LinkLower

/-! # A copied block that cannot grow another depth-two column must be a repetition -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

namespace Copies
variable {R N : Mat} {k q : Nat}

structure Block (R : Mat) : Prop where
  pos : 0 < R.length
  head : col R 0 = (1,1,0)
  rest : ∀ j, 0 < j → j < R.length → 2 ≤ entry R 0 j

structure Prefix (P R N : Mat) : Prop where
  large : Fixed.Large P
  block : Block R
  eq : N.take (P.length+R.length) = P ++ R

theorem Prefix.bound (h : Prefix P R N) : P.length+R.length ≤ N.length := by
  have hh := congrArg List.length h.eq
  rw [List.length_take,List.length_append] at hh;omega

theorem Prefix.left (h : Prefix P R N) (hi : i < P.length) : col N i = col P i := by
  rw [← col_take _ (by omega : i < P.length+R.length),h.eq,
    ← col_take _ hi,List.take_left]

theorem Prefix.right (h : Prefix P R N) (hi : i < R.length) :
    col N (P.length+i) = col R i := by
  rw [← col_take _ (by omega : P.length+i < P.length+R.length),h.eq,Blocks.col_right]

theorem Prefix.start (h : Prefix P R N) : col N P.length = (1,1,0) :=
  (h.right h.block.pos).trans h.block.head

theorem Prefix.depth (h : Prefix P R N) (hl : P.length < i) (hi : i < P.length+R.length) :
    2 ≤ entry N 0 i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl.le
  have he : entry N 0 (P.length+j) = entry R 0 j := congrArg Prod.fst (h.right (by omega))
  rw [he];exact h.block.rest _ (by omega) (by omega)

theorem Prefix.pos (h : Prefix P R N) (hp : 0 < i) (hi : i < P.length+R.length) :
    0 < entry N 0 i := by
  rcases lt_trichotomy i P.length with hl|rfl|hl
  · have he : entry N 0 i = entry P 0 i := congrArg Prod.fst (h.left hl)
    rw [he];exact h.large.atomic.2 _ hp hl
  · rw [e0_of_col h.start];decide
  exact lt_of_lt_of_le (by decide) (h.depth hl hi)

theorem Prefix.suffix (h : Prefix P R N) (hl : j+R.length = P.length)
    (hc : ∀ i, i < R.length → col N (j+i) = col N (P.length+i)) :
    ∃ Q, P = Q ++ R := by
  refine ⟨P.take j,?_⟩
  have he : P.drop j = R := by
    apply List.ext_getElem (by rw [List.length_drop];omega)
    intro i hi hi'
    have hh := hc i hi'
    rw [h.left (by omega),h.right hi'] at hh
    rw [List.getElem_drop]
    simpa only [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : j+i < P.length),
      List.getElem?_eq_getElem hi',Option.getD_some] using hh
  exact (List.take_append_drop j P).symm.trans (by rw [he])

theorem Prefix.repeated (hl : r+L+1 = M.length) (hh : Anc0 M r (r+L))
    (h : Prefix P R (TRIO.gexp M r L d e n))
    (hL : 0 < L) (hx : r+L < P.length+R.length)
    (hi : P.length+R.length < (TRIO.gexp M r L d e n).length)
    (hd : entry (TRIO.gexp M r L d e n) 0 (P.length+R.length) ≤ 1) :
    ∃ Q, P = Q ++ R := by
  rw [TRIO.gexp_length hl] at hi
  let u := P.length+R.length-r
  let k := u/L
  let q := u%L
  have he : P.length+R.length = r+(k*L+q) := by
    unfold k q
    rw [Nat.mul_comm,Nat.div_add_mod];unfold u;omega
  have hk : k < n := (Nat.div_lt_iff_lt_mul hL).mpr (by unfold u;omega)
  have hk1 : 0 < k := Nat.div_pos (by unfold u;omega) hL
  have hq : q < L := Nat.mod_lt _ hL
  rw [he,entry0_gexp_mir hl hk hq] at hd
  have hq0 : q = 0 := by
    by_contra hn
    have hb := h.pos (i := r+(k*L+0)) (by have := Nat.mul_pos hk1 hL;omega) (by omega)
    rw [entry0_gexp_mir hl hk hL,Nat.add_zero] at hb
    have := anc0_e0_lt (anc_between hh (r+q) (by omega) (by omega)) (by omega)
    omega
  rw [hq0,Nat.add_zero] at he hd
  have hk2 : 2 ≤ k := by
    by_contra! hn
    rw [show k = 1 by omega,one_mul] at he;omega
  have hd0 : d = 0 := by
    by_contra hn
    have := Nat.mul_le_mul_left k (by omega : 1 ≤ d)
    omega
  subst d
  rw [Nat.mul_zero,Nat.add_zero] at hd
  let j := k-1
  have hj : j < n := by omega
  have hj1 : 0 < j := by omega
  have hlen : r+j*L+L = P.length+R.length := by
    rw [he,show k*L = j*L+L by rw [← Nat.succ_mul,show j.succ = k by omega],Nat.add_assoc]
  have hjp : P.length = r+j*L := by
    rcases lt_trichotomy P.length (r+j*L) with ht|ht|ht
    · have hg := h.depth ht (by omega)
      rw [show r+j*L = r+(j*L+0) by omega,entry0_gexp_mir hl hj hL,Nat.add_zero,Nat.mul_zero] at hg
      omega
    · exact ht
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le ht.le
    have hg := h.pos (i := r+(j*L+0)) (by have := Nat.mul_pos hj1 hL;omega) (by omega)
    rw [entry0_gexp_mir hl hj hL,Nat.add_zero] at hg
    have hb := e0_of_col h.start
    have hvL : v < L := by have := h.block.pos;omega
    rw [show P.length = r+(j*L+v) by omega,entry0_gexp_mir hl hj hvL] at hb
    have := anc0_e0_lt (anc_between hh (r+v) (by omega) (by omega)) (by omega)
    omega
  have hstart := h.start
  rw [hjp,show r+j*L = r+(j*L+0) by omega,col,TRIO.gexp_getD_mir hl hj hL] at hstart
  simp only [Nat.mul_zero,Nat.add_zero,Prod.mk.injEq,← entry_eq,
    if_pos (TRIO.le1_refl (by omega : r < M.length))] at hstart
  have he0 : e = 0 := by
    by_contra hn
    have hr : r < P.length := by have := Nat.mul_pos hj1 hL;omega
    have hc := h.large.free r hr
    rw [← h.left hr,← col_take _ (by omega : r < r+L),gexp_take_x hl (by omega),
      col_take _ (by omega : r < r+L),col_eq_entries] at hc
    apply hc
    have := Nat.mul_pos hj1 (Nat.pos_of_ne_zero hn)
    simp only [Prod.mk.injEq];omega
  subst e
  have hprev : r+(j-1)*L+R.length = P.length := by
    have ht : j*L = (j-1)*L+L := by rw [← Nat.succ_mul,show (j-1).succ = j by omega]
    omega
  apply h.suffix hprev
  intro i hi'
  rw [hjp,Nat.add_assoc,Nat.add_assoc,col,col,TRIO.gexp_getD_mir hl (by omega : j-1 < n)
    (by omega : i < L),TRIO.gexp_getD_mir hl hj (by omega : i < L)]
  simp


theorem Prefix.transport (h : Prefix P R N) (hh : N.take j = M.take j)
    (hl : P.length+R.length ≤ j) : Prefix P R M := by
  have h' := congrArg (List.take (P.length+R.length)) hh
  rw [List.take_take,List.take_take,min_eq_left hl] at h'
  exact ⟨h.large,h.block,h'.symm.trans h.eq⟩

theorem Prefix.first (hs : Std M) (h : Prefix P R M) {G : Prop}
    (step : ∀ {N : Mat} {r L d e n : Nat}, r+L+1 = N.length → Anc0 N r (r+L) →
      standard (TRIO.gexp N r L d e n) → Prefix P R (TRIO.gexp N r L d e n) →
      0 < L → r+L < P.length+R.length →
      P.length+R.length < (TRIO.gexp N r L d e n).length → entry N 0 0 = 0 → G) : G := by
  induction hs with
  | sro =>
    have hh := h.start
    have hl := h.bound
    have hp : P.length < 5 := by change _ ≤ 5 at hl;have := h.block.pos;omega
    generalize P.length = i at hh hp
    exfalso;interval_cases i <;> revert hh <;> decide
  | @exp M n hs ih =>
    rcases sInvX_std' hs with he|hu
    · subst M
      have hc := h.start
      have hl := h.bound
      rw [expand_SRO_eq,Mlen_length] at hl
      rw [expand_SRO_eq,Mlen_col (by have := h.block.pos;omega),bcol] at hc
      exfalso;split_ifs at hc <;> simp only [Prod.mk.injEq] at hc <;> omega
    have hi := h.bound
    have hr := h.block.pos
    have hne : M ≠ [] := by intro e;subst M;change _ ≤ 0 at hi;omega
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [expand_zero_last hne hz] at hi h
      rw [List.length_take] at hi
      exact ih (h.transport (j := M.length-1) (by simp [List.take_take]) (by omega))
    have hlen : 2 ≤ M.length := by
      by_contra he
      apply hz
      rw [show M.length-1 = 0 by omega,col_eq_entries,hu.e00,hu.r01 _ hu.e00,
        hu.r12 _ (hu.r01 _ hu.e00)]
    have hz' : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
        TRIO.entry M 2 (M.length-1) = 0) :=
      fun hh => hz (Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2))
    obtain ⟨r,hr'⟩ := parLast_of hu.e00 hu.r01 hu.r12 hz
    have hrl := par_lt _ _ _ _ hr'
    have hl : r+(M.length-1-r)+1 = M.length := by omega
    have he := expand_eq_gexp _ n hlen hz' hr'
    by_cases hx : P.length+R.length ≤ r+(M.length-1-r)
    · apply ih
      rw [he] at hi h
      by_cases hn : n = 0
      · subst n
        rw [TRIO.gexp_length hl] at hi
        exact h.transport (j := r) (by simp [TRIO.gexp,TRIO.gcopies,List.take_take]) (by omega)
      exact h.transport (gexp_take_x hl (by omega)) hx
    have hs' : standard (expand M (n+1)) := ⟨.exp _ hs,expand_ne_SRO hs _⟩
    have ht : Prefix P R (expand M (n+1)) := by
      obtain ⟨Q,hq⟩ := expansion_prefix M (Nat.le_succ n)
      exact h.transport (j := (expand M n).length) (by rw [hq,List.take_left,List.take_length]) hi
    have hi' : P.length+R.length < (expand M (n+1)).length := by
      rw [he,TRIO.gexp_length hl] at hi
      rw [expand_eq_gexp _ _ hlen hz' hr',TRIO.gexp_length hl,Nat.succ_mul];omega
    rw [expand_eq_gexp _ _ hlen hz' hr'] at ht hi' hs'
    apply step hl _ hs' ht (by omega) (by omega) hi' hu.e00
    rw [show r+(M.length-1-r) = M.length-1 by omega]
    exact anc0_of_par _ _ _ _ hr'

theorem Prefix.grow (hs : Std M) (h : Prefix P R M) (hf : ¬ ∃ Q, P = Q ++ R) :
    standard (P ++ R ++ [(2,0,0)]) := by
  apply h.first hs
  intro N r L d e n hl hh hs' ht hL hx hi' _
  have hd : 2 ≤ entry (TRIO.gexp N r L d e n) 0 (P.length+R.length) := by
    by_contra! hc
    exact hf (Prefix.repeated hl hh ht hL hx hi' (by omega))
  exact Index.LinkFirst.down (by decide) hd
    (Sibling.extend hs' ht.eq hi' (col_eq_entries _ _)).2

theorem grow (hp : Fixed.Large P) (hr : Block R) (hs : standard (P ++ R))
    (hf : ¬ ∃ Q, P = Q ++ R) : standard (P ++ R ++ [(2,0,0)]) :=
  Prefix.grow hs.1 ⟨hp,hr,by rw [← List.length_append,List.take_length]⟩ hf

#print axioms grow
end Copies
end Ytosk.Inverse.Weak
