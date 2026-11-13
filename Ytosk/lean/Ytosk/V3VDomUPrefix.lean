import Ytosk.V3KAG2Prefix

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/- The proposed prefix premises do not imply the VDomU component bound.
   The suffix of V' can have a large argument even though its head is below
   the head of V. Adding a absorbs all of V', including that argument. -/
namespace VDomUPrefixCounterexample

def V : T := psi one z z
def a : T := psi V z z
def bound : T := psi a z z
def g : T := psi bound z z
def W : T := psi z g z
def V' : T := app V W

theorem shift_eq : shf V V' a = a := by
  have hsub : sub a V = a := by decide
  have hn : ¬ V < V := lt_irrefl' V
  rw [shf, hsub]
  unfold a
  rw [sh_psi_le hn, sh_z]
  decide

theorem premises :
    isOT V = true ∧ isOT V' = true ∧ isOT a = true ∧ isOT z = true ∧
    isOT (shf V V' a) = true ∧ z ≤ V ∧ V ≤ a ∧ V < V' ∧ V' = app V W := by
  rw [shift_eq]
  decide

theorem lost_component : g ∈ comps z V' ∧
    ¬ (g ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps z (shf V V' a), g ≤ d) := by
  rw [shift_eq]
  decide

theorem conclusion_false : ¬ (∀ t ∈ comps z V',
    t ≤ psi (shf V V' a) z z ∨ ∃ d ∈ comps z (shf V V' a), t ≤ d) := by
  intro h
  exact lost_component.2 (h g lost_component.1)

theorem vDomU_false : ¬ VDomU V V' a [] z := by
  intro h
  have hh := h g lost_component.1
  rcases hh with hb | hz | hc
  · exact lost_component.2 (Or.inl hb)
  · have hzero : spArg a z (sumN []) = z := by decide
    rw [hzero, sh_z] at hz
    have hn : ¬ g ≤ z := by decide
    exact hn hz
  · exact lost_component.2 (Or.inr hc)

#print axioms premises
#print axioms shift_eq
#print axioms lost_component
#print axioms conclusion_false
#print axioms vDomU_false

end VDomUPrefixCounterexample
end Ytosk.V3Main.SeedPF
