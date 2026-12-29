import Inverse.VaultReturnLevelStep

/-! # An effective rewrite descends to a bottom-zero return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def RiseStep (M : Mat) (i a q : Nat) :=
  (q = 0 ∧ Immediate M i a ∧ (valuation M).v a = (valuation M).v i) ∨
  (q = 1 ∧ Heart M i a 1)

theorem hop_of_step (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hi : entry M 2 i = 0) (hc : k ∈ CL M i)
    {w e B : T} (ot : isOT (psi w e z) = true)
    (ge : (valuation M).v i ≤ (valuation M).v k) (low : (valuation M).v k < w)
    (big : step ((valuation M).v i) B w e z ≤ argAt M k) :
    ∃ a q, k ≤ a ∧ a < M.length ∧ RiseStep M i a q ∧ rk true a < rk true i ∧
      (valuation M).v a = (valuation M).v k ∧
      step ((valuation M).v i) B w e z ≤ argAt M a := by
  have child := cl_mem_children hc
  obtain ⟨ik,hk⟩ := mem_children child
  have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hc).2
  have rank := (h.rank _ (ik.trans hk)).2.1 _ child cnt.1 cnt.2
  have sub := (h.rank _ hk).1.trans rank
  rcases lt_trichotomy (entry M 1 k) (entry M 1 i) with lt|eq|gt
  · exact ((child_below_parent H h hh prev child sub hr lt).not_ge ge).elim
  · have hz : entry M 2 k = 0 := of_not_not fun hn => eq.le.not_gt (row_two H.std hc hn)
    have le := same_level_bound H h hh prev hi hz eq child sub hr
    exact ⟨k,0,le_rfl,hk,.inl ⟨rfl,⟨child,eq.symm,hi,hz⟩,le.antisymm ge⟩,rank,rfl,big⟩
  have par := par1_of_child (mem_children_iff.mp child).2 gt
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have next (a) (ha : a < M.length) (hp : Ytosk.par M 1 a = some i)
      (hz : entry M 2 a = 0) : RiseStep M i a 1 :=
    .inr ⟨rfl,le1_par1_up (le1_self (ik.trans hk)) hp ha,
      by have := T0H10Core.par1_row_eq_succ X.r1s hp;omega,hi,hz,par_lt _ _ _ _ hp⟩
  by_cases bot : entry M 2 k = 0
  · exact ⟨k,1,le_rfl,hk,next k hk par bot,rank,rfl,big⟩
  obtain ⟨a,ha,hz,mid,eq,hit⟩ := one_child_reaches H h hh
    (fun nn h' => prev nn (h'.trans rank)) child gt (by have := X.z2 k;omega)
    (rank.trans hr) ot low big
  have ca := cl_mem_children ha
  obtain ⟨ka,al⟩ := mem_children ca
  have cnt' : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
  exact ⟨a,1,ka.le,al,next a al (par1_same_of_eq al (mem_children_iff.mp ca).2 mid par) hz,
    ((h.rank _ hk).2.1 _ ca cnt'.1 cnt'.2).trans rank,eq,hit⟩


#print axioms hop_of_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
