import Inverse.VaultSeedChain

/-! # Prepend a common summand when the original argument is fixed -/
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

theorem prepend {V G A X Y : T} (hr : Route V G X Y)
    (hf : sh V (level V G) (app A X) = app A X) : Route V G (app A X) (app A Y) := by
  induction A with
  | z => exact hr
  | psi a b c _ _ ih =>
    change sh V (level V G) (psi a b (app c X)) = psi a b (app c X) at hf
    by_cases h : V < a
    · rw [sh_psi_gt h] at hf
      obtain ⟨ha,hb,hc⟩ := psi.inj hf
      exact .sum (by rw [sh_psi_gt h,ha,hb,sh_z]) (ih hc)
    rw [sh_psi_le h] at hf
    exact .sum (by rw [sh_psi_le h,sh_z]) (ih (psi.inj hf).2.2)

theorem append_leaf {A K : List Nat} {v : T} (hs : standard M) (hg : Good3 M (valuation M))
    (ht : topped M d = true) (hl : CL M r = A ++ d::K) :
    t2B v (valuation M) (A ++ [d]) =
      app (t2B v (valuation M) A) (psi ((valuation M).v d) z z) := by
  have hc := consistent hs.1 hs.2
  have X := (sInvXJ_std hs.1 hs.2).1
  have hm : d ∈ CL M r := by simp [hl]
  have hdm := (mem_children (cl_mem_children hm)).2
  have ho := o_cl_eq hc hg hdm
  rw [empty X.toSInv hdm ht] at ho
  change (valuation M).o d = psi ((valuation M).v d) z z at ho
  obtain ⟨hi,hd⟩ := cl_vals hc hg ((mem_children (cl_mem_children hm)).1.trans hdm)
  rw [show CL M r = (A ++ [d]) ++ K by simp [hl],List.map_append] at hi hd
  obtain ⟨he,hh⟩ := append_step (v:=v) (ρ:=valuation M)
    (fun e h => hi _ (List.mem_append_left _ (List.mem_map_of_mem h))) (List.pairwise_append.mp hd).1 ho
  rw [he,step,if_neg (fun h => T.not_lt_z _ h.1),step_add hh]

#print axioms append_leaf

end Indirect
end Ytosk.Inverse.ThirdRow

