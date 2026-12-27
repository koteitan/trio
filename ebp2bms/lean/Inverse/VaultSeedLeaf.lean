import Inverse.VaultSeedPropagate

/-! # A terminal index comparison suffices at an arbitrary height -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

variable {G : T} (H : Context M P p r q d G rk)
include H


def TipRoute (M P : Mat) (r j : Nat) (G : T) :=
  Route ((valuation M).v r) G (psi ((valuation M).v j) z z) (psi ((valuation P).v j) z z)

theorem Context.at_leaf {A : List Nat}
    (hi : Line M r q d i) (hl : rk true i < rk true r)
    (ha : CL M i = A ++ [j]) (hj : Line M r q d j) (hn : CL M j = [])
    (ht : TipRoute M P r j G) : Resolved M P r d i G := by
  have ha' := (H.list hi.seen.1.2.1 hi.seen.1.1.ne').trans ha
  have hn' := (H.list hj.seen.1.2.1 hj.seen.1.1.ne').trans hn
  obtain ⟨hv',he'⟩ := H.same ha ha' hj.seen.1.2.1
  have hh : acc P i A = acc M i A := by unfold acc t2B;rw [hv',he']
  obtain ⟨hm,_,hlm⟩ := stage H.left.std H.leftGood ha
  obtain ⟨hp,_,hlp⟩ := stage H.right.std H.rightGood ha'
  have hx : input M j = z := by rw [input,hn];rfl
  have hy : input P j = z := by rw [input,hn'];rfl
  rw [hx] at hm hlm
  rw [hy] at hp hlp
  rw [step,if_neg (fun h => T.not_lt_z _ h.1),step_add hlm] at hm
  rw [step,if_neg (fun h => T.not_lt_z _ h.1),step_add hlp,hh] at hp
  have hf := H.fixed_input hi hl
  have eq : input M i = app (acc M i A) (psi ((valuation M).v j) z z) := by
    change acc M i (CL M i) = _
    rwa [ha]
  have eq' : input P i = app (acc M i A) (psi ((valuation P).v j) z z) := by
    change acc P i (CL P i) = _
    rwa [ha']
  rw [eq] at hf
  unfold Resolved
  rw [eq,eq']
  refine ⟨prepend ht hf,_,_,_,_,_,rfl,rfl,.inr (.inr ?_)⟩
  intro a h₁ ho he
  have hv := H.leftGood.ot_v _ H.ready.size
  unfold TipRoute at ht
  have ht' : psi ((valuation P).v j) z z < psi ((valuation M).v j) z z :=
    (ht.bounds hv H.ot H.limit 0).2
  have hlt := (psi_lt_psi_z_iff.mp ht').resolve_right (fun he => T.not_lt_z _ he.2)
  refine ⟨fun h => lt_of_not_ge fun h' => ?_,fun h => h.trans hlt⟩
  exact ht.no_fixed hv H.ot (isOT_psi_zz ho) (by rw [sh_psi_gt h₁,he,sh_z])
    (le_psi_sub h') (psi_lt_psi_z_iff.mpr (.inl h))

#print axioms Context.at_leaf

end Indirect
end Ytosk.Inverse.ThirdRow

