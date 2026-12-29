import Inverse.VaultReturnLift

/-! # Reduction to the first unequal column for all three comparisons

An aligned return is closed by equality at the last matching cut.
For a strict drop the two evaluations agree at every earlier cut.
The upper bound is requested at the very next cut on the left.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF AT0 Divergence ReturnTree
open Principal (standard)
variable {M : Mat} {p i j d k t s n : Nat} {rk : Bool → Nat → Nat}

theorem aligned_bound (H : Data M p) (hv : Prior M) (f : First M i k)
    (hik : i < k) (hi : entry M 2 i = 0) (hk : entry M 2 k = 0)
    (he : Aligned M i k (M.length-k)) :
    (valuation M).o k ≤ (valuation (M.take p)).o i := by
  have := H.len
  have := anc0_lt_len f.path hik.ne
  have sync := synced_return H.std hv f hik hi hk (by omega) he
  have eq := (sync _ le_rfl 0 (by omega)).1
  rw [Nat.add_zero,Nat.add_zero,Nat.add_sub_of_le (by omega),List.take_length] at eq
  rw [← eq]
  exact prior_le H.std hv (by omega) (by omega) (by omega)

structure Back (M : Mat) (p i k : Nat) (rk : Bool → Nat → Nat) : Prop where
  first : First M i k
  bottom : entry M 2 i = 0 ∧ entry M 2 k = 0
  smaller : rk true k < rk true i
  equal : (valuation M).v k = (valuation M).v i
  nonempty : CL M k ≠ []
  obstacle : Obstacle ((valuation M).v i) (kids (M.take p) i) (kids M k)
  cause : ∃ (A : List Nat) (j d : Nat) (y w : T), CL (M.take p) i = A ++ [j] ∧
    (valuation (M.take p)).o j < (valuation M).o j ∧
    (valuation M).v i < (valuation M).v j ∧ Reentry M i j d k ∧
    (valuation M).o j = psi ((valuation M).v j) y z ∧
    (valuation M).o k = psi ((valuation M).v i) w z ∧
    (valuation M).o j < w ∧ y < w ∧
    add (t2B ((valuation M).v i) (valuation M) A) (Om ((valuation M).v j)) < w ∧
    ¬ Matched M i k ∧
    ¬ SmallerAfter (t2B ((valuation M).v i) (valuation M) A) ((valuation M).v j) y w ∧
    ¬ AfterRewrite (t2B ((valuation M).v i) (valuation M) A) ((valuation M).v j) y w

theorem back_bound (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk i)
    (test : ∀ k t, Back M p i k rk → ReturnGap M i k t → Synced M i k t →
      Paid M i k t true 0) : HardReturns M p i rk := by
  intro A j d k y w he hu hr hk hl hve hem hy ho hjw hyw hBw ha hc hd bad
  obtain ⟨_,hi,hk'⟩ := return_rows H.std h hk hl hve hem
  have hik := hk.1.1.le.trans_lt (mem_children hk.2.1).1
  rcases compare_return H.std h hk hl hve hem with al|⟨t,g⟩
  · exact aligned_bound H hv hk.first hik hi hk' al
  have src : Back M p i k rk := ⟨hk.first,⟨hi,hk'⟩,hl,hve,hem,bad,
    A,j,d,y,w,he,hu,hr,hk,hy,ho,hjw,hyw,hBw,ha,hc,hd⟩
  have := g.size
  have := H.len
  have sync := synced_return H.std hv hk.first hik hi hk' (by omega) g.same
  have bound : (valuation M).o k ≤ (valuation (M.take (i+t+1))).o i := test k t src g sync
  exact bound.trans (prior_le H.std hv (by omega) (by omega) (by omega))

/-- A common interface to strict differences, with a possible
translation of the first row. -/
structure Split (M : Mat) (d j t : Nat) : Prop where
  before : d < j
  pos : 0 < t
  size : j+t < M.length
  same : Aligned M d j t
  drop : TRIO.collt (col M (j+t)) (translateCol M d j t)
  sync : Synced M d j t
  origin : (∃ i, d ∈ children M i ∧ j ∈ children M i ∧ Gap M d j t) ∨
    (First M d j ∧ entry M 2 d = 0 ∧ entry M 2 j = 0 ∧ ReturnGap M d j t)

theorem Context.split {b : Bool} (ctx : Context M p n rk d j t s b) (hs : standard M)
    (hv : Prior M) : Split M d j t := by
  obtain ⟨_,src,_⟩ := ctx.source
  obtain ⟨i,hd,hj⟩ := src.siblings
  have g := ctx.gap
  have := ctx.within
  have X := (sInvXJ_std hs.1 hs.2).1
  have hz : entry M 0 d = entry M 0 j := by
    rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2]
  refine ⟨g.before,by omega,g.size,?_,?_,synced hs hv hd hj g,.inl ⟨i,hd,hj,g⟩⟩
  · intro a ha
    have he := g.same a ha
    rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
    exact ⟨by omega,he.2⟩
  have hh := g.drop
  rw [colLtB,decide_eq_true_eq,entry_col M (d+t)] at hh
  simpa only [translateCol,hz,Nat.sub_self,Nat.add_zero,TRIO.collt] using hh

theorem Back.split (back : Back M p i k rk) (g : ReturnGap M i k t) (sync : Synced M i k t) :
    Split M i k t :=
  ⟨g.before,g.pos,g.size,g.same,g.drop,sync,.inr ⟨back.first,back.bottom.1,back.bottom.2,g⟩⟩

#print axioms aligned_bound
#print axioms back_bound
#print axioms Context.split
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
