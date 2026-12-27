import Inverse.WeakCapCut

/-! # A standard continuation starting at the first copied (110) -/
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

namespace Replay
open Copies (Prefix)
variable {R N : Mat} {m k : Nat}

def Source (P N : Mat) :=
  (P.length + P.length ≤ N.length ∧ col N (P.length+1) = (2,2,1) ∧
    (∀ i < P.length, entry N 0 (P.length+i) = entry P 0 i + 1) ∧
    (2 < P.length → 2 ≤ entry P 0 2 → 0 < entry P 1 2 → 2 ≤ entry N 1 (P.length+2)) ∧
    (∀ i < P.length, entry N 2 (P.length+i) = entry P 2 i)) ∨
  ∃ j, 0 < j ∧ j < P.length ∧ P.length + (P.length-j) ≤ N.length ∧
    ∀ i < P.length-j, col N (P.length+i) = col P (j+i)


theorem copied (hl : r+L+1 = M.length) (hh : Anc0 M r (r+L))
    (hm : standard P)
    (h : Prefix P [(1,1,0)] (TRIO.gexp M r L d e n))
    (hL : 0 < L) (hx : r+L ≤ P.length) (hz : entry M 0 0 = 0)
    (hf : col P 1 = (1,1,1)) : Source P (TRIO.gexp M r L d e n) := by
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
  have hsize : P.length+L ≤ (TRIO.gexp M r L d e n).length := by
    rw [TRIO.gexp_length hl]
    have := Nat.mul_le_mul_right L hk
    rw [Nat.succ_mul] at this
    omega
  by_cases hr : r = 0
  · subst r
    rw [hz,Nat.zero_add] at hd
    have hk' : k = 1 ∧ d = 1 := by simpa using hd
    rw [hk'.1,one_mul,Nat.zero_add] at he
    have hlen := h.large.length
    have ht : 1 < P.length := by omega
    have hv := h.left ht
    have hv' := h.left (by omega : 0 < P.length)
    rw [← col_take _ (by omega : 1 < 0+L),gexp_take_x hl (by omega),
      col_take _ (by omega : 1 < 0+L),hf] at hv
    rw [← col_take _ (by omega : 0 < 0+L),gexp_take_x hl (by omega),
      col_take _ (by omega : 0 < 0+L),Principal.head (⟨P,hm⟩ : trio.State)] at hv'
    have h1 : TRIO.le1 M 0 1 := by
      have hb : 1 < M.length := by omega
      refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
      have hy : par M 0 1 = some 0 := by
        rw [par0_spec,hz,e0_of_col hv]
        exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
      rw [par,hy,climb,if_pos (by rw [e1_of_col hv',e1_of_col hv];decide)]
    have hstart := h.start
    rw [show P.length = 0+(k*L+0) by rw [hk'.1,he];simp,col,
      TRIO.gexp_getD_mir hl hk hL] at hstart
    simp only [Nat.add_zero,Prod.mk.injEq,← entry_eq,
      if_pos (TRIO.le1_refl (by omega : 0 < M.length)),e1_of_col hv',hk'.1,one_mul] at hstart
    have hlast : col N (P.length+1) = (2,2,1) := by
      rw [show P.length+1 = 0+(k*L+1) by rw [hk'.1,he];simp,col,
        TRIO.gexp_getD_mir hl hk (by omega : 1 < L)]
      simp only [Nat.zero_add,if_pos h1,← entry_eq,e0_of_col hv,e1_of_col hv,e2_of_col hv,
        Prod.mk.injEq,hk'.1,hk'.2,one_mul]
      simp [show e = 1 by omega]
    have htwo : 2 < P.length → 2 ≤ entry P 0 2 → 0 < entry P 1 2 →
        2 ≤ entry N 1 (P.length+2) := by
      intro h2 h0 hr
      have hcol := h.left h2
      rw [← col_take _ (by omega : 2 < 0+L),gexp_take_x hl (by omega),
        col_take _ (by omega : 2 < 0+L)] at hcol
      have hc0 : entry M 0 2 = entry P 0 2 := congrArg Prod.fst hcol
      have hc1 : entry M 1 2 = entry P 1 2 := congrArg (fun c => c.2.1) hcol
      rw [show P.length+2 = 0+(k*L+2) by rw [hk'.1,he];simp,entry,
        TRIO.gexp_getD_mir hl hk (by omega : 2 < L)]
      change 2 ≤ entry M 1 2 + _
      simp only [Nat.zero_add,hc1,hk'.1,one_mul,show e = 1 by omega]
      by_cases he' : entry P 1 2 = 1
      · have hle : TRIO.le1 M 0 2 := by
          have hb : 2 < M.length := by omega
          refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
          have hp : par M 0 1 = some 0 := by
            rw [par0_spec,hz,e0_of_col hv]
            exact ⟨by decide,by decide,by intros;omega⟩
          have hp' : par M 0 2 = some 1 := by
            rw [par0_spec,hc0,e0_of_col hv]
            exact ⟨by decide,by omega,by intros;omega⟩
          rw [par,hp',climb,if_neg (by rw [e1_of_col hv,hc1,he'];decide),
            hp,climb,if_pos (by rw [e1_of_col hv',hc1,he'];decide)]
        rw [if_pos hle,he']
      split <;> omega
    have keep (i : Nat) (hi : i < P.length) : entry N 2 (P.length+i) = entry P 2 i := by
      have hv := h.left hi
      rw [← col_take _ (by omega : i < 0+L),gexp_take_x hl (by omega),
        col_take _ (by omega : i < 0+L)] at hv
      rw [show P.length+i = 0+(k*L+i) by rw [hk'.1,he];simp,entry,
        TRIO.gexp_getD_mir hl hk (by omega : i < L)]
      simp only [Nat.zero_add]
      exact congrArg (fun c => c.2.2) hv
    refine .inl ⟨by omega,hlast,?_,htwo,keep⟩
    intro i hi
    have hv := h.left hi
    rw [← col_take _ (by omega : i < 0+L),gexp_take_x hl (by omega),
      col_take _ (by omega : i < 0+L)] at hv
    rw [show P.length+i = 0+(k*L+i) by rw [hk'.1,he];simp,
      entry0_gexp_mir hl hk (by omega : i < L),Nat.zero_add,hk'.1,hk'.2]
    rw [show entry M 0 i = entry P 0 i from congrArg Prod.fst hv]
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
  refine .inr ⟨r+j*L,by omega,by omega,by omega,?_⟩
  intro i hi
  rw [← h.left (by omega : r+j*L+i < P.length),he,Nat.add_assoc,col,
    TRIO.gexp_getD_mir hl hk (by omega : i < L),Nat.add_assoc,col,
    TRIO.gexp_getD_mir hl hj (by omega : i < L)]
  simp

theorem source (hs : standard P) (hp : Fixed.Large P) (hf : col P 1 = (1,1,1)) :
    ∃ N, standard N ∧ N.take (P.length+1) = diag P ∧ Source P N := by
  have hd : standard (diag P) := Epsilon.diag_std ⟨⟨P,hs⟩,hp.atomic⟩ hp.free
  have he : Prefix P [(1,1,0)] (diag P) :=
    ⟨hp,Finite.block_ok 0,by rw [← List.length_append];exact List.take_length⟩
  apply he.first hd.1
  intro N r L d e n hl hh ht h hL hx _ hz
  change r+L < P.length+1 at hx
  exact ⟨_,ht,h.eq,copied hl hh hs h hL (by omega) hz hf⟩

#print axioms source
end Replay
end Ytosk.Inverse.Weak
