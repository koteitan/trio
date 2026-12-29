import Inverse.VaultReturnHeartMatch

/-! # The row-one guard survives matched and smaller heartwood shifts -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical
namespace HeartMatch
variable (g : HeartMatch M i k r t)
include g

theorem middle (hu : u < t) :
    entry M 1 (k+u) = entry M 1 (i+u) + (if TRIO.le1 M i (i+u) then r else 0) :=
  e1_of_col (g _ hu)

theorem base (ht : 0 < t) (hi : i < M.length) :
    entry M 1 k = entry M 1 i + r := by
  simpa only [Nat.add_zero,if_pos (le1_self hi)] using g.middle (u:=0) ht

theorem ancestor (hu : u ≤ t) (hb : b ≤ u)
    (he : entry M 0 (k+u) = entry M 0 (i+u) + (entry M 0 k - entry M 0 i)) :
    (Anc0 M (i+b) (i+u) ↔ Anc0 M (k+b) (k+u)) := by
  by_cases eq : b = u
  · subst b;exact iff_of_true (.refl _) (.refl _)
  have := g.depth (by omega : b < t)
  have dep (v) (hv : v ≤ u) :
      entry M 0 (k+v) = entry M 0 (i+v) + (entry M 0 k - entry M 0 i) := by
    rcases lt_or_eq_of_le hv with lt|e
    · exact g.depth (by omega)
    rwa [e]
  constructor
  · intro ha
    apply path_of_depth (by omega)
    intro x hx hx'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ x)
    have := dep v (by omega)
    have := anc0_interval ha (i+v) (by omega) (by omega)
    omega
  intro ha
  apply path_of_depth (by omega)
  intro x hx hx'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ x)
  have := dep v (by omega)
  have := anc0_interval ha (k+v) (by omega) (by omega)
  omega

theorem pull (ht : 0 < t) (hu : u ≤ t) (hl : i+u < M.length)
    (he : entry M 0 (k+u) = entry M 0 (i+u) + (entry M 0 k - entry M 0 i))
    (hm : entry M 1 (k+u) ≤ entry M 1 (i+u)+r) (hy : TRIO.le1 M k (k+u)) :
    TRIO.le1 M i (i+u) := by
  have path := row_one hy
  have hi : Anc0 M i (i+u) := by
    apply path_of_depth (by omega)
    intro x hx hx'
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hx.le
    have := anc0_interval path (k+b) (by omega) (by omega)
    have := g.depth (u:=0) ht
    simp only [Nat.add_zero] at this
    rcases lt_or_eq_of_le hx' with lt|e
    · have := g.depth (by omega : b < t);omega
    have : b = u := by omega
    subst b;omega
  apply (le1_window hl hi).mpr
  intro x hx hx' hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hx.le
  have bu := hx'.le
  have hb := (g.ancestor hu (by omega : b ≤ u) he).mp hx'
  have h := (le1_window hy.2.1 path).mp hy _ (anc_between path _ (by omega) hb.le) hb (by omega)
  have := g.base ht (by omega)
  rcases lt_or_eq_of_le bu with lt|e
  · have := g.middle (by omega : b < t)
    split at this <;> omega
  have : b = u := by omega
  subst b;omega

theorem guarded (hu : u < t) (hl : i+u < M.length) (hr : k+u < M.length) :
    TRIO.le1 M i (i+u) ↔ TRIO.le1 M k (k+u) := by
  refine ⟨?_,g.pull (by omega) hu.le hl (g.depth hu)
    (by rw [g.middle hu];split <;> omega)⟩
  intro h
  have path := row_one h
  have hk : Anc0 M k (k+u) := (g.ancestor hu.le (Nat.zero_le _) (g.depth hu)).mp path
  apply (le1_window hr hk).mpr
  intro x hx hx' hn
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hx.le
  have := hx'.le
  have hb := (g.ancestor hu.le (by omega : b ≤ u) (g.depth hu)).mpr hx'
  have hi := anc_between path (i+b) (by omega) hb.le
  have w := (le1_window hl path).mp h
  have hg : TRIO.le1 M i (i+b) :=
    (le1_window (by omega : i+b < M.length) hi).mpr (fun _ h₁ h₂ => w _ h₁ (h₂.trans hb))
  have := w _ hi hb (by omega)
  rw [g.middle (by omega),if_pos hg,g.base (by omega) (by omega)]
  omega

end HeartMatch

#print axioms HeartMatch.guarded
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
