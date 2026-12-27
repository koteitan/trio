import Inverse.WeakFaceStandard

/-! # Depth one in the original copy forces the second row to increase -/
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
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


def Fresh (P N : Mat) := RootsCopy P N ∧
    ∀ i < P.length, 0 < i → entry P 0 i = 1 → 2 ≤ entry N 1 (P.length+i)

theorem fresh_rows (hl : r+L+1 = M.length) (hh : Anc0 M r (r+L))
    (hm : standard P)
    (h : Prefix P [(1,1,0)] (TRIO.gexp M r L d e n))
    (hL : 0 < L) (hx : r+L ≤ P.length) (hz : entry M 0 0 = 0)
    (hf : col P 1 = (1,1,1)) : Fresh P (TRIO.gexp M r L d e n) ∨ EarlierCopy P (TRIO.gexp M r L d e n) := by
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
  have _hsize : P.length+L ≤ (TRIO.gexp M r L d e n).length := by
    rw [TRIO.gexp_length hl]
    have := Nat.mul_le_mul_right L hk
    rw [Nat.succ_mul] at this
    omega
  by_cases hr : r = 0
  · subst r
    rw [hz,Nat.zero_add] at hd
    have hk' : k = 1 ∧ d = 1 := by simpa using hd
    rw [hk'.1,one_mul,Nat.zero_add] at he

    rcases copied hl hh hm h hL hx hz hf with ⟨hs,hv,h0,h1,h2⟩|hr
    · refine .inl ⟨⟨hs,hv,h0,h1,h2,?_⟩,?_⟩
      · intro i hi
        have hv := h.left hi
        rw [← col_take _ (by omega : i < 0+L),gexp_take_x hl (by omega),
          col_take _ (by omega : i < 0+L)] at hv
        rw [show P.length+i = 0+(k*L+i) by rw [hk'.1,he];simp,entry,entry,
          TRIO.gexp_getD_mir hl hk (by omega : i < L)]
        simp only [Nat.zero_add]
        change entry P 1 i ≤ entry M 1 i + _
        rw [show entry M 1 i = entry P 1 i from congrArg (fun c => c.2.1) hv]
        omega
      intro i hi hp hdep
      have left (j : Nat) (hj : j < P.length) : col M j = col P j := by
        have hv := h.left hj
        rw [← col_take _ (by omega : j < 0+L),gexp_take_x hl (by omega),
          col_take _ (by omega : j < 0+L)] at hv
        exact hv
      have hi' : SInvX P := (sInvX_std' hm.1).resolve_left hm.2
      have hm0 : entry M 1 0 = 0 := (congrArg (fun c => c.2.1) (left 0 (by omega))).trans
        (hi'.r01 _ hi'.e00)
      have hstart := h.start
      rw [show P.length = 0+(k*L+0) by rw [hk'.1,he];simp,col,
        TRIO.gexp_getD_mir hl hk hL] at hstart
      simp only [Nat.add_zero,Prod.mk.injEq,← entry_eq,
        if_pos (TRIO.le1_refl (by omega : 0 < M.length)),hm0,hk'.1,one_mul] at hstart
      have pos : 0 < entry M 1 i := by
        rw [show entry M 1 i = entry P 1 i from congrArg (fun c => c.2.1) (left i hi)]
        by_contra! hn
        have hr : entry P 1 i = 0 := by omega
        exact h.large.free i hi (by rw [col_eq_entries,hdep,hr,hi'.r12 _ hr])
      have hl1 : TRIO.le1 M 0 i := by
        have hb : i < M.length := by omega
        refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
        have hp0 : par M 0 i = some 0 := by
          rw [par0_spec,hz,show entry M 0 i = 1 from (congrArg Prod.fst (left i hi)).trans hdep]
          refine ⟨hp,by decide,?_⟩
          intro j hj hj'
          rw [show entry M 0 j = entry P 0 j from congrArg Prod.fst (left j (by omega))]
          exact h.large.atomic.2 _ hj (by omega)
        rw [par,hp0,climb,if_pos (by rw [hm0];exact decide_eq_true pos)]
      rw [show P.length+i = 0+(k*L+i) by rw [hk'.1,he];simp,entry,
        TRIO.gexp_getD_mir hl hk (by omega : i < L)]
      simp [hl1,← entry_eq,hk'.1,show e = 1 by omega]
      omega
    exact .inr hr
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

theorem fresh (hs : standard P) (hp : Fixed.Large P) (hf : col P 1 = (1,1,1)) :
    ∃ N, standard N ∧ N.take (P.length+1) = diag P ∧ (Fresh P N ∨ EarlierCopy P N) := by
  have hd : standard (diag P) := Epsilon.diag_std ⟨⟨P,hs⟩,hp.atomic⟩ hp.free
  have he : Prefix P [(1,1,0)] (diag P) :=
    ⟨hp,Finite.block_ok 0,by rw [← List.length_append];exact List.take_length⟩
  apply he.first hd.1
  intro N r L d e n hl hh ht h hL hx _ hz
  change r+L < P.length+1 at hx
  exact ⟨_,ht,h.eq,fresh_rows hl hh hs h hL (by omega) hz hf⟩


#print axioms fresh
end Replay

namespace Stairs
open Copies (Prefix Block)
open Upper (threshold)
open Sibling (Copy copy row)
open Blocks (Edge Face)
open Quad (block limit next_col fourth cases_three)
open Quad.End (band before_five fan_eq from_four)
variable {c : Nat × Nat × Nat} {R N : Mat} {k : Nat}

theorem from_middle (ha : Atomic P) (hf : col P 1 = (1,1,1)) (hl : 1 < P.length)
    (hs : standard (Alternating.limit P ++ [(3,1,0)])) : standard (limit P ++ [(2,2,0)]) := by
  let N := Alternating.limit P ++ [(3,1,0)]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := Alternating.len P
  have ht : col N (Alternating.limit P).length = (3,1,0) := Blocks.col_right _ [(3,1,0)] 0
  have hp : N.take P.length = P := by simp [N,Alternating.form,List.append_assoc]
  have hz : col N 0 = (0,0,0) := Principal.head (⟨_,hs⟩ : trio.State)
  have hf' : col N 1 = (1,1,1) := by rw [← col_take _ hl,hp,hf]
  have hc (j : Nat) (hj : j < 3) : col N (P.length+j) = col Alternating.tailM j := by
    rw [← col_take _ (by omega : P.length+j < (Alternating.limit P).length)]
    unfold N;rw [List.take_left,Alternating.form,Blocks.col_right]
  have h1 : col N P.length = (1,1,0) := hc 0 (by decide)
  have h2 : col N (P.length+1) = (2,2,1) := hc 1 (by decide)
  have h3 : col N (P.length+2) = (3,2,0) := hc 2 (by decide)
  have h0 := (Woods.Seat.start hi ha hp).parent (e0_of_col h1)
  have hp' : par N 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col h2,e0_of_col h1];exact ⟨by omega,by decide,by intros;omega⟩
  have hq : par N 0 (Alternating.limit P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col ht,e0_of_col h2]
    exact ⟨by omega,by decide,fun i h h' => by rw [show i = P.length+2 by omega,e0_of_col h3]⟩
  have hu : par N 1 (Alternating.limit P).length = some 0 := by
    rw [par,hq,he,climb,if_neg (by rw [← he,e1_of_col h2,e1_of_col ht];decide),
      hp',climb,if_neg (by rw [← he,e1_of_col h1,e1_of_col ht];decide),h0,climb,
      if_pos (by rw [← he,e1_of_col hz,e1_of_col ht];decide)]
  have hh : Copy N (Alternating.limit P) 0 3 0 :=
    copy (row _ _) hu (by decide) (by rw [e0_of_col hz];rfl) rfl
  obtain ⟨hj,hj'⟩ := hh.after (i:=1) (by omega)
  rw [Nat.zero_add,e0_of_col hf'] at hj'
  have hs' := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hh.first hs hz).1 hj hj').2
  apply from_three
  rw [Quad.form]
  exact Index.LinkFirst.down (by decide) (by decide) hs'


theorem higher (h : Edge band A) (hs : standard (Alternating.limit A.1 ++ [c]))
    (hc : TRIO.collt (3,0,0) c) : standard (limit A.1 ++ [(2,2,0)]) := by
  have hh := h.large.length
  apply from_middle h.large.atomic (Upper.front h.above) (by omega)
  obtain ⟨d,r,t⟩ := c
  simp only [TRIO.collt] at hc
  by_cases hd : 4 ≤ d
  · exact Levels.lower_index_all (by decide) (from_four (Index.LinkFirst.down (by decide) hd hs))
      (by decide)
  have he : d = 3 := by omega
  subst d
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hr : 1 ≤ r := by
    by_contra! hl
    have hh : col (Alternating.limit A.1 ++ [(3,r,t)]) (Alternating.limit A.1).length = (3,r,t) :=
      Blocks.col_right _ [(3,r,t)] 0
    have he := hi.r12 _ ((e1_of_col hh).trans (show r = 0 by omega))
    rw [e2_of_col hh] at he;omega
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) hr

theorem upgrade (h : Edge band A) (hs : standard (Badge.ext A.1 (3,2,1))) : standard (limit A.1 ++ [(2,2,0)]) := by
  obtain ⟨ha,hb,he⟩ := Badge.pair_cols A.1 (3,2,1)
  have hp : par (Badge.ext A.1 (3,2,1)) 2 (Badge.base A.1).length = some A.1.length := by
    rw [Badge.len] at he
    rw [par,Badge.high_parent rfl rfl,Badge.len,climb,if_pos (by rw [e2_of_col ha,e2_of_col he];decide)]
  unfold Badge.ext at ha
  have hh : Copy (Badge.ext A.1 (3,2,1)) (Badge.base A.1) A.1.length 2 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col ha];rfl) (by rw [e1_of_col ha];rfl)
  obtain ⟨hi,hc⟩ := hh.after (i:=1) (by rw [Badge.len];omega)
  rw [e0_of_col hb] at hc
  have ht := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hh.first hs ha).1 hi hc).2
  exact higher h ht (.inl (show 3 < 2+2 by decide))


theorem above (h : Edge (line k) A) (hs : standard (limit A.1 ++ [(2,2,0)])) :
    standard (A.1 ++ line k) := by
  have he : Edge (line 0) A := initial_edge (n:=k) (by simpa using h)
  rw [line,← List.append_assoc]
  exact many (follow he hs) k

theorem replay (h : Edge (line k) A) (hs : standard N)
    (he : N.take (A.1.length+4) = limit A.1)
    (hp : 0 < j) (hj : j+4 ≤ A.1.length)
    (hl : A.1.length+(A.1.length-j) ≤ N.length)
    (hv : ∀ i < A.1.length-j, col N (A.1.length+i) = col A.1 (j+i)) :
    standard (A.1 ++ line k) := by
  have hi := Blocks.drop h.clean (by omega : j < A.1.length) hp
  have hd : A.1.drop j = block ++ A.1.drop (j+4) := by
    have hh : (A.1.drop j).take 4 = block := by
      apply List.ext_getElem
      · simp [block];omega
      intro i hi hi'
      have hi4 : i < 4 := hi'
      have hh := hv i (by omega)
      rw [← col_take _ (by omega : A.1.length+i < A.1.length+4),he,Quad.limit,Blocks.col_right] at hh
      rw [List.getElem_take,List.getElem_drop]
      simpa [col,List.getD_eq_getElem?_getD,hi',show j+i < A.1.length by omega] using hh.symm
    rw [← hh,← List.drop_drop,List.take_append_drop]
  rw [hd,line,TRIO.seqlex_append_cancel] at hi
  have ht : N.take (A.1.length+(A.1.length-j)) = A.1 ++ A.1.drop j := by
    apply List.ext_getElem
    · rw [List.length_take,min_eq_left hl,List.length_append,List.length_drop]
    intro i hi hi'
    rw [List.getElem_take]
    by_cases hg : i < A.1.length
    · rw [List.getElem_append_left hg]
      have hh : N.take A.1.length = A.1 := by
        have := congrArg (List.take A.1.length) he
        rw [List.take_take,min_eq_left (by omega),Quad.limit,List.take_left] at this;exact this
      have hc : col N i = col A.1 i := by rw [← col_take _ hg,hh]
      simpa [col,List.getD_eq_getElem?_getD,hg,show i < N.length by omega] using hc
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hg)
    rw [List.length_append,List.length_drop] at hi'
    have hh := hv m (by omega)
    rw [List.getElem_append_right (by omega),List.getElem_drop]
    simpa [col,List.getD_eq_getElem?_getD,show j+m < A.1.length by omega,
      show A.1.length+m < N.length by omega] using hh
  have hs' := Sibling.take (i:=A.1.length+(A.1.length-j)) hs
  rw [ht,hd,← List.append_assoc] at hs'
  simpa only [Nat.zero_add] using transfer (A:=A) (k:=0) (n:=k) (by simpa using h) hs' hi


set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem fan_higher : standard (limit Fan.summit.1 ++ [(2,2,0)]) :=
  Locate.accepts_iff.mp (by decide)

theorem standard_line (g : Edge (line k) A) : standard (A.1++line k) := by
  by_cases hf : A = Fan.summit
  · subst A;exact above g fan_higher
  cases k with
  | zero => exact Quad.standard_block g
  | succ k =>
    have h : Edge band A := initial_edge (k:=1) (n:=k) (by rw [Nat.add_comm];exact g)
    obtain ⟨N,hs,he,hr⟩ := Replay.fresh A.2 h.large (Upper.front h.above)
    have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
        Stripe.Good (col N (A.1.length+2)) ∧
        (col N (A.1.length+2) = (3,2,0) →
         A.1.length+3 < N.length ∧ 3 ≤ entry N 0 (A.1.length+3) ∧
         (col N (A.1.length+3) = (3,0,0) →
          N.take (A.1.length+4) = limit A.1 → standard (A.1 ++ line (k+1)))) := by
      rcases hr with ⟨⟨hl,hv,hh,hr,hz,hm⟩,hh1⟩|⟨j,hj0,hj,hl,hv⟩
      · obtain ⟨ha,hb⟩ := Triple.first_three h.above
        refine ⟨hv,by omega,⟨?_,hr ha hb (Stripe.first h.above)⟩,?_⟩
        · change 3 ≤ entry N 0 _
          rw [hh 2 ha];omega
        intro hc
        have ht := (hz 2 ha).symm.trans (e2_of_col hc)
        obtain ⟨hi,hd⟩ := next_col h.above ht
        refine ⟨by omega,by rw [hh 3 hi];omega,?_⟩
        intro hd'
        have hp : 4 < A.1.length := by
          by_contra! he'
          have h0 := hh 3 hi
          have h1 := hm 3 hi
          rw [e0_of_col hd'] at h0
          rw [e1_of_col hd'] at h1
          exact hf (fan_eq h.above (by omega) ht (by omega) (by omega))
        have h4 := h.large.atomic.2 4 (by decide) hp
        have hv := hh 4 hp
        intro hv'
        have hc : TRIO.collt (2,1,0) (col N (A.1.length+4)) := by
          rw [col_eq_entries]
          simp only [TRIO.collt]
          by_cases he : entry A.1 0 4 = 1
          · have := hh1 _ hp (by decide) he;omega
          omega
        have hh' := (Sibling.extend hs hv' (by omega) rfl).2
        rw [line,← List.append_assoc]
        exact beyond (k:=0) (A:=A) (before_five h) hh' hc _
      have h0 := hv 0 (by omega)
      rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : A.1.length < A.1.length+1),
        he,lastcol] at h0
      obtain ⟨hu,hk,hg⟩ := Stripe.third (Quad.prev (before_five h)) hj h0.symm
      refine ⟨(hv 1 (by omega)).trans hu,by omega,by rw [hv 2 (by omega)];exact hg,?_⟩
      intro hc
      rw [hv 2 (by omega)] at hc
      obtain ⟨hi,hd⟩ := fourth (before_five h) hj h0.symm hc
      refine ⟨by omega,by rw [e0_of_col (hv 3 (by omega))];exact hd,?_⟩
      intro _ hv'
      exact replay g hs hv' hj0 (by omega) hl hv
    obtain ⟨hc,hi,hg,h4⟩ := hh
    have ht : N.take (A.1.length+2) = Badge.base A.1 := by
      rw [(Sibling.extend hs he (by omega) hc).1]
      simp [diag,Badge.base,Badge.pair,Badge.marked]
    rcases cases_three hg (P := A.1) (Sibling.extend hs ht hi rfl).2 with hz|hz
    · obtain ⟨hl,hd,h5⟩ := h4 hz
      have hv := (Sibling.extend hs ht hi hz).1
      by_cases hy : col N (A.1.length+3) = (3,0,0)
      · have hv' : N.take (A.1.length+4) = limit A.1 := by
          rw [Quad.form];exact (Sibling.extend hs hv hl hy).1
        exact h5 hy hv'
      apply above g
      apply higher h (Sibling.extend hs hv hl rfl).2
      change TRIO.collt (3,0,0) (col N (A.1.length+3))
      rw [col_eq_entries] at hy ⊢
      simp only [TRIO.collt,Prod.mk.injEq] at hy ⊢
      omega
    exact above g (upgrade h (Sibling.extend hs ht hi hz).2)


def strip (k n : Nat) : Mat := line k ++ List.replicate n (2,0,0)
def height (k n : Nat) := app (app threshold (mulT (Om one) k)) (natT n)

theorem extend (k n : Nat) : Face.Extension (strip k n) (height k n) := by
  induction n with
  | zero =>
    rw [strip,List.replicate_zero,List.append_nil,height,show natT 0 = z from rfl,app_z_right]
    have f := ready k
    exact ⟨f.face,f.level.toLevel,first k,standard_line,fun h s hl =>
      f.tree h.large s (Upper.lower s h.above) hl (standard_line h)⟩
  | succ n ih =>
    have hm : height k (n+1) = app (height k n) one := by
      unfold height
      rw [app_assoc _ (natT n) one]
      clear ih
      congr 1
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (psi z z) ih
    rw [hm,strip,List.replicate_succ',← List.append_assoc]
    exact ih.succ

#print axioms standard_line
#print axioms extend
end Stairs
end Ytosk.Inverse.Weak

