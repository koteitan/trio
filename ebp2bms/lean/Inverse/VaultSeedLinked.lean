import Inverse.VaultSeedShared

/-! # Discharge every path through an arbitrary number of high sibling upgrades -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
variable (h : Case M r L) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
  (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
include h hp hne



open Extension.Walk
def Linked (M : Mat) (r q : Nat) := ∃ A d, CL M r = A ++ [d] ∧ Chain M r q d

theorem linked_here (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Twins M (valuation M)) (hnc : ¬ Counted M r q) (hl : Linked M r q) : Seed M r L q := by
  obtain ⟨A,d,he,hd⟩ := hl
  have hn := le_refl 2
  have hs := h.standard_step 2
  have hg := good _ h.std
  have gn := good _ hs
  have hv := (levels h hp hne hg hn gn).2.1
  have hh := (value_q h hp hne hg).2
  have hu := Thin.Proved.Ytosk.qn_vqlt h.std.1 h.std.2
    (Thin.basic h.std hg (rk_std h.std.1 h.std.2).choose_spec) h.len h.par hp hne
  rw [hh] at hu
  have hpr : (expand M 2).take (r+L) = M.take (r+L) := by
    rw [h.gexp];exact gexp_take_x h.len (by omega)
  obtain ⟨hdq,hr,hv',hm,hn'⟩ := hd.tables h.std hs hg gn
    hpr (par_lt _ _ _ _ hp) hh hv (qnS_gt ..) hu
  have hcl := (short h hp hne hnc).1
  have he' := (layout h hp hne hn).1
  rw [← hcl,he,List.append_assoc,List.singleton_append] at he'
  have h₁ : input M r =
      app (t2B ((valuation M).v r) (valuation M) A) (psi ((valuation M).v d) z z) := by
    rw [input,he,append_leaf h.std hg hm he]
  have h₂ : start M r q =
      app (t2B ((valuation M).v r) (valuation M) A) (psi ((valuation (expand M 2)).v d) z z) := by
    have hm : start M r q = t2B ((valuation M).v r) (valuation (expand M 2)) (prior M r q) := by
      unfold start t2B
      rw [List.map_congr_left (fun i hi => earlier h hp hne hn hi)]
    rw [hm,← hcl,he,append_leaf hs gn hn' he']
    unfold t2B
    rw [shared h hp hne hnc (good _ (h.standard_step 1)) he]
  have hf := fixes h hp hne hg ht hnc
  rw [h₁] at hf
  unfold Seed
  rw [h₁,h₂]
  exact prepend (.index (gn.ot_v _ (hdq.trans ((par_lt _ _ _ _ hp).trans (h.cut hn).size))) hv' hr) hf

theorem linked (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Matching) (hnc : ¬ Counted M r q) (hl : Linked M r q) : Seed M r L q :=
  linked_here h hp hne good (ht _ h.std) hnc hl

#print axioms linked

end Indirect
end Ytosk.Inverse.ThirdRow

