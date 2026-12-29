import Inverse.VaultReturnOneFresh

/-! # The shared subtree before a raised upgrade target -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Fence (M : Mat) (d j t s r : Nat) : Prop where
  window : Chain M d j t
  rise : RaisedAt M d j t s (d+r+1)
  jump : upg M (d+r) = some (d+r+1)

namespace Fence
variable (f : Fence M d j t s r)
include f

theorem limits : s < r ∧ r < t := by
  have g := f.window
  have := f.rise.path.le
  have X := (sInvXJ_std g.std.1 g.std.2).1
  obtain ⟨m,k,hk⟩ := anchor X f.jump
  have hp := (mem_children_iff.mp hk.right).2
  rw [(mem_children_iff.mp f.rise.child).2] at hp
  cases hp
  have := (mem_children hk.left).1
  have := hk.earlier
  omega

theorem inside (hu : s < u) (hu' : u ≤ r) :
    ¬ Anc0 M (d+u) (d+r+1) ∧ ¬ Anc0 M (j+u) (j+r+1) := by
  have g := f.window
  have := g.offset g.std
  have := f.limits
  have X := (sInvXJ_std g.std.1 g.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp f.rise.child).2
  have := anc0_interval (anc0_of_child f.rise.child) (d+u) (by omega) (by omega)
  have := (g.same s (by omega)).1
  have := (g.same u (by omega)).1
  have le : entry M 0 (j+r+1) ≤ entry M 0 (j+s)+1 := by
    rcases lt_or_eq_of_le (show r+1 ≤ t by omega) with lt|eq
    · have h := (g.same (r+1) lt).1
      simp only [← Nat.add_assoc] at h
      omega
    have hd := g.drop
    rw [entry_col M (j+t)] at hd
    simp only [TRIO.collt] at hd
    rw [← eq,← Nat.add_assoc,← Nat.add_assoc] at hd
    omega
  constructor <;> intro h <;> have := anc0_e0_lt h (by omega) <;> omega

theorem inactive (hu : s < u) (hu' : u ≤ r) :
    ¬ Anc0 M (d+u) (d+t) ∧ ¬ Anc0 M (j+u) (j+t) := by
  have := f.limits
  obtain ⟨hl,hr⟩ := f.inside hu hu'
  exact ⟨fun h => hl (anc_between h _ (by omega) (by omega)),
    fun h => hr (anc_between h _ (by omega) (by omega))⟩

theorem child (hu : s < u) (hu' : u ≤ r) (hk : k ∈ children M (d+u)) : k ≤ d+r := by
  by_contra! h
  exact (f.inside hu hu').1 (anc_between (anc0_of_child hk) _ (by omega) h)

theorem lift : Lift (M.take (d+t)) (M.take (j+t)) (d+s) (j+s) (t-s) := by
  have g := f.window
  have := g.before
  have := g.size
  have := f.limits
  have hz := f.rise.bottom
  have dep := anc0_interval ((anc0_of_child f.rise.child).trans f.rise.path)
  have e := g.same s (by omega)
  refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),e.2.2,hz],?_⟩,
    ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hz],?_⟩,?_,?_,?_⟩
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact dep x hx (by omega)
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ x)
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    have := (g.same b (by omega)).1
    have := dep (d+b) (by omega) (by omega)
    omega
  · intro a ha
    rw [Nat.add_assoc,Nat.add_assoc j,entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega)]
    have := (g.same (s+a) (by omega)).1
    omega
  · intro a ha
    rw [Nat.add_assoc,Nat.add_assoc j,entry_take M 1 (by omega),entry_take M 1 (by omega)]
    exact (g.same _ (by omega)).2.1
  intro a ha
  rw [Nat.add_assoc,Nat.add_assoc j,entry_take M 2 (by omega),entry_take M 2 (by omega)]
  exact (g.same _ (by omega)).2.2

theorem transport (hu : s ≤ u) (hu' : u+1 < t) (hb : s ≤ b)
    (h : upg M (d+u) = some (d+b)) : upg M (j+u) = some (j+b) := by
  rw [← upg_take M (by omega : j+u+1 < j+t)]
  rw [← upg_take M (by omega : d+u+1 < d+t)] at h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [← Nat.add_assoc] at h ⊢
  exact f.lift.upgrade (by omega) h

end Fence

#print axioms Fence.inactive
#print axioms Fence.transport
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
