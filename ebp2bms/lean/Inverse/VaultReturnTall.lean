import Inverse.VaultReturnHop

/-! # Principal increments persist along a rewrite below their level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def Tall (V x : T) := ∃ W, lev x = add V (omega W) ∧ omega one ≤ omega W

theorem Tall.above {V x : T} (ht : Tall V x) : V < lev x := by
  obtain ⟨W,e,h⟩ := ht
  rw [e]
  exact (lt_add_principal z z V).trans_le
    (add_le_add_left _ ((show one ≤ omega one by decide).trans h))

theorem Tall.change {V U x : T} (ht : Tall V x) (lt : U < lev x)
    (step : U = V ∨ ∃ S, U = add V (omega S)) : Tall U x := by
  rcases step with rfl|⟨S,rfl⟩
  · exact ht
  obtain ⟨W,e,h⟩ := ht
  exact ⟨W,e.trans (add_omega_absorb (lt.trans_eq e)).symm,h⟩

theorem positive_increment (h : Ready M (valuation M) rk n)
    (hr : rk true i < rk true n) (hc : k ∈ CL M i)
    (rise : entry M 1 i < entry M 1 k) (hz : entry M 2 k ≠ 0) :
    ∃ W, (valuation M).v k = add ((valuation M).v i) (omega W) ∧ omega one ≤ omega W := by
  have ch := cl_mem_children hc
  obtain ⟨ik,hk⟩ := mem_children ch
  have hi := ik.trans hk
  have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hc).2
  have rank := (h.rank _ hi).2.1 _ ch cnt.1 cnt.2
  have par := par1_of_child (mem_children_iff.mp ch).2 rise
  have hsub := (h.rank _ hk).1.trans (rank.trans hr)
  have hp : Pieces (blocks M (valuation M) k) := by
    apply pieces_iff.mpr
    intro b hb eb v h'
    have hvk := (((h.rank _ hk).2.2 (by omega)).2.2 hz b hb eb v h').trans hsub
    exact ⟨h.out _ (mem_children h').2 hvk,o_psi_form h.cons (mem_children h').2⟩
  have he := subscript h.cons hk (by omega) hz par (h.sub _ hi ((h.rank _ hi).1.trans hr)) hp
  have ready : Ready M (valuation M) rk i :=
    ⟨h.cons,h.rank,hi,fun x hx hl => h.sub _ hx (hl.trans hr),fun x hx hl => h.out _ hx (hl.trans hr)⟩
  have mn := ready.minimum hc (by omega) hz
  rw [par,he] at mn
  refine ⟨_,he,?_⟩
  exact le_of_not_gt fun lt => mn.not_gt (add_lt_add_left _ lt)

theorem child_increment (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hi : entry M 2 i = 0) (hc : k ∈ CL M i)
    (ge : (valuation M).v i ≤ (valuation M).v k) :
    (valuation M).v k = (valuation M).v i ∨
    ∃ S, (valuation M).v k = add ((valuation M).v i) (omega S) := by
  have child := cl_mem_children hc
  obtain ⟨ik,hk⟩ := mem_children child
  have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hc).2
  have rank := (h.rank _ (ik.trans hk)).2.1 _ child cnt.1 cnt.2
  have sub := (h.rank _ hk).1.trans rank
  rcases lt_trichotomy (entry M 1 k) (entry M 1 i) with lt|eq|gt
  · exact ((child_below_parent H h hh prev child sub hr lt).not_ge ge).elim
  · have hz : entry M 2 k = 0 := of_not_not fun hn => eq.le.not_gt (row_two H.std hc hn)
    exact .inl ((same_level_bound H h hh prev hi hz eq child sub hr).antisymm ge)
  by_cases bot : entry M 2 k = 0
  · exact .inr ⟨z,raised_one H h child ((h.rank _ (ik.trans hk)).1.trans hr) bot gt⟩
  obtain ⟨W,e,_⟩ := positive_increment h hr hc gt bot
  exact .inr ⟨W,e⟩


#print axioms Tall.change
#print axioms child_increment
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
