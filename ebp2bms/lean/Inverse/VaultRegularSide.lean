import Inverse.VaultRegularSub

/-! # Recover child order while comparing the old columns -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open OrderProof ThirdRow AT0
variable (good : Terms) (H : Scene M N r L q n) (hg : Good3 M (valuation M))
include good H hg

open Indirect
theorem out (R : Rk M rk) (hi : i < r+L) (hr : i ≠ r) (hq : i ≠ q)
    (hv : (valuation N).v i ≤ (valuation M).v i)
    (ho : ∀ j, j < r+L → rk true j < rk true i → (q ≠ r → j ≠ q) →
      Dec N j ∧ (valuation N).o j ≤ (valuation M).o j) :
    Dec N i ∧ (valuation N).o i ≤ (valuation M).o i := by
  have hs := H.source.std
  have gn := good _ H.std
  have hm : i < M.length := by have := H.source.len;omega
  have hn := hi.trans H.size
  have C := consistent hs.1 hs.2
  have D := consistent H.std.1 H.std.2
  have he := (Thin.Proved.Ytosk.Inverse.OrderProof.Scene.side good H hi hr hq).1
  rw [Dec,cvals_eq_mapC D]
  rcases AT0.nil_or_snoc (CL M i) with ha|⟨A,j,ha⟩
  · have hem := he.trans ha
    have hd : ((CL N i).map (valuation N).o).Pairwise (fun a b => b ≤ a) := by simp [hem]
    refine ⟨hd,?_⟩
    rw [o_cl_eqT D gn hn hd,o_cl_eq C hg hm,hem,ha];exact le_psi_sub hv
  have hj : j ∈ CL M i := by simp [ha]
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hj' := cl_mem_children hj
  obtain ⟨hl,hd⟩ := H.child hr hq hj'
  obtain ⟨hdj,hh⟩ := ho j hl ((R i hm).2.1 _ hj' hc.1 hc.2) hd
  rw [Dec,cvals_eq_mapC D] at hdj
  have hjN : (valuation N).o j = psi ((valuation N).v j) (input N j) z :=
    o_cl_eqT D gn (hl.trans H.size) hdj
  obtain ⟨hv',hu⟩ := Thin.Proved.Ytosk.Inverse.OrderProof.Scene.fixed good H hi hr hq ha
  have hp : ((CL N i).map (valuation N).o).Pairwise (fun a b => b ≤ a) := by
    rw [he,ha,List.map_append,List.map_singleton,hu]
    apply pairwise_snoc_lower _ hh
    have hp := (cl_vals C hg hm).2
    rwa [ha,List.map_append,List.map_singleton] at hp
  refine ⟨hp,?_⟩
  rw [o_cl_eqT D gn hn hp,o_cl_eq C hg hm,he]
  have hj₀ := cl_valsT (i:=i) D gn
  rw [he,ha] at hp hj₀
  obtain ⟨hk,_⟩ := append_step (v:=(valuation N).v i) (ρ:=valuation N) (fun _ hx => hj₀ _ (List.mem_map_of_mem hx)) hp hjN
  change acc N i (A ++ [j]) = step _ (acc N i A) _ _ _ at hk
  have h₁ := gn.ot_o j (hl.trans H.size)
  rw [hjN] at h₁ hh
  rw [o_cl_eq C hg (mem_children hj').2] at hh
  obtain ⟨hk',h₂,_⟩ := stage hs hg ha
  have ha' : acc N i A = acc M i A := by unfold acc t2B;rw [hv',hu]
  rw [ha]
  change psi _ (acc N i _) z ≤ psi _ (acc M i _) z
  rw [hk,hk',hv',ha']
  exact psi_arg_le (step_mono_mix h₁ h₂ hh (Thin.Proved.Ytosk.Inverse.OrderProof.Scene.zeroOr good H hl hd))

#print axioms out


end Ytosk.Inverse.Regularity

