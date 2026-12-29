import Inverse.VaultReturnLowOrder

/-! # A reversal in any row must occur at a high child and launch a raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

theorem high_in_prefix (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (mem : x ∈ CL (M.take b) c) (zero : entry M 2 x = 0)
    (kid : k ∈ CL (M.take b) x) (gt : succ ((valuation (M.take b)).v x) < lev ((valuation (M.take b)).o k)) :
    entry M 1 x < entry M 1 k ∧ entry M 2 k = 1 ∧
      Tall ((valuation (M.take b)).v x) ((valuation (M.take b)).o k) := by
  have ch := cl_mem_children kid
  rw [children_take,List.mem_filter] at ch
  have kl : k < b := of_decide_eq_true ch.2
  have := (mem_children ch.1).1
  have top : entry M 2 k = 1 := by
    by_contra bad
    have := (sInvXJ_std hs.1 hs.2).1.z2 k
    have leaf : ZeroChild M x k := ⟨ch.1,zero,by omega⟩
    rcases lt_or_ge (entry M 1 x) (entry M 1 k) with hi|lo
    · exact gt.ne (leaf.prior_succ hs hv safe bl mem kl hi).symm
    have flat : FlatChild M x k := ⟨ch.1,lo,zero⟩
    exact gt.not_ge ((flat.prior hs hv safe bl mem kl).trans (lt_succ_iff.mpr le_rfl).le)
  have up := lt_of_not_ge (fun lo => (by have := flat_zero hs zero lo ch.1;omega : False))
  refine ⟨up,top,tall_counted (Sibling.take hs) (hv _ bl).1.1 kid ?_ ?_⟩
  · rw [entry_take M 1 kl,entry_take M 1 (by omega)];exact up
  rw [entry_take M 2 kl,top];decide

structure HighPivot (M : Mat) (rk : Bool → Nat → Nat) (i : Nat) (B : List T)
    (P : List T) (y : T) : Prop where
  front : ∃ L, B = (P ++ [y]) ++ L
  drop : ∃ x R, kids M i = P ++ x::R ∧ x < y
  high : ∀ e ∈ P ++ [y], Tall ((valuation M).v i) e
  hit : spArg ((valuation M).v i) z (sumN (P ++ [y])) ≤ argAt M i
  chase : ∃ j k a L D w, LastRise M rk i (P ++ [y]) j k a L D w

theorem high_pivot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true i)) (lower : Broad.BelowRank M rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i)) (sm : rk true i < rk true n)
    (hi : i < M.length) (bot : entry M 2 i = 0) (row : Row B)
    (source : ∀ e ∈ B, succ ((valuation M).v i) < lev e → Tall ((valuation M).v i) e)
    (hit : spArg ((valuation M).v i) z (sumN B) ≤ argAt M i)
    (win : Outrun B (kids M i)) :
    ∃ P y, HighPivot M rk i B P y ∧ succ ((valuation M).v i) < lev y := by
  obtain ⟨P,l,R,w,t,x,v,b,el,er,drop,_⟩ :=
    win.rewrite (V:=(valuation M).v i) row (earlier_row h hh hi sm) hit
  have ge : succ ((valuation M).v i) < lev (psi w t z) := by
    by_contra! le
    rw [el] at row hit
    exact successor_order H hv h hh prior lower sharp sm hi bot le_rfl row le er hit
      (.inr ⟨[],l,R,_,_,rfl,rfl,drop⟩)
  have front : B = (P ++ [psi w t z]) ++ l := by simp [el]
  rw [front] at row hit
  have short := initial_row row
  have high : ∀ e ∈ P ++ [psi w t z], Tall ((valuation M).v i) e := by
    intro e he
    exact source _ (by rw [front];exact List.mem_append_left _ he) (row_level short ge _ he)
  have goal := (ordered_le row short (.inl ⟨l,rfl⟩) (a:=(valuation M).v i)).trans hit
  refine ⟨P,_,⟨⟨_,front⟩,⟨_,_,er,drop⟩,high,goal,?_⟩,ge⟩
  exact Broad.Chase.last_rise H hv h hh prior lower sharp sm hi bot short high
    (.inr ⟨P,[],R,_,_,rfl,er,drop⟩) goal


#print axioms high_pivot
#print axioms high_in_prefix
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
