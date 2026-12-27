import Inverse.VaultSeedLaneIndex

/-! # Transport an inner comparison through matching counted frames -/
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

def acc (M : Mat) (i : Nat) (A : List Nat) := t2B ((valuation M).v i) (valuation M) A

theorem stage {A K : List Nat} (hs : standard M) (hg : Good3 M (valuation M))
    (ha : CL M i = A ++ j::K) :
    acc M i (A ++ [j]) = step ((valuation M).v i) (acc M i A) ((valuation M).v j) (input M j) z ∧
    isOT (psi ((valuation M).v j) (input M j) z) = true ∧
    ∀ w ∈ summands (acc M i A), psi ((valuation M).v j) (input M j) z ≤ w := by
  have hm : j ∈ CL M i := by simp [ha]
  obtain ⟨hi,hd⟩ := mem_children (cl_mem_children hm)
  have hC := consistent hs.1 hs.2
  have ho : (valuation M).o j = psi ((valuation M).v j) (input M j) z := o_cl_eq hC hg hd
  obtain ⟨hj,hk⟩ := cl_vals hC hg (hi.trans hd)
  rw [show CL M i = (A ++ [j]) ++ K by simp [ha],List.map_append] at hj hk
  obtain ⟨hh,hu⟩ := append_step (v:=(valuation M).v i) (ρ:=valuation M)
    (fun e h => hj _ (List.mem_append_left _ (List.mem_map_of_mem h))) (List.pairwise_append.mp hk).1 ho
  exact ⟨hh,by rw [← ho];exact hg.ot_o _ hd,hu⟩

theorem Fork.stage {A K : List Nat} {V G : T} (H : Fork M P p r q)
    (hg : Good3 M (valuation M)) (gp : Good3 P (valuation P))
    (ha : CL M i = A ++ [j]) (hb : CL P i = A ++ j::K) (hj : j < q)
    (hv : V < s) (hi : (valuation M).v i ≤ s)
    (hj₁ : (valuation M).v j = s) (hj₂ : (valuation P).v j = s)
    (he : EndAt V G s (input M j) (input P j)) :
    EndAt V G s (acc M i (A ++ [j])) (acc P i (A ++ [j])) := by
  obtain ⟨hv',he'⟩ := H.same ha hb hj
  have hh : acc P i A = acc M i A := by unfold acc t2B;rw [hv',he']
  obtain ⟨hm,hom,hlm⟩ := Indirect.stage H.left.std hg ha
  obtain ⟨hp,hop,hlp⟩ := Indirect.stage H.right.std gp hb
  rw [hm,hp,hv',hh,hj₁,hj₂]
  rw [hj₁] at hom hlm
  rw [hj₂] at hop hlp
  rw [hh] at hlp
  exact he.up hv hi hom hop hlm hlp

#print axioms Fork.stage

end Indirect
end Ytosk.Inverse.ThirdRow

