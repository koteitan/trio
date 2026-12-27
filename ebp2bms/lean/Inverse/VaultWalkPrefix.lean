import Inverse.VaultWalkRegular

/-! # Recover every intermediate standard form from ordinary Good3 on prefixes -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem new_small (H : Data M p) (h : Ready M ρ rk i) (hj : j ∈ CL M i)
    (hn : j ∉ CL (M.take p) i) (hp : p ∈ children M j)
    (he : ρ.o j = psi (ρ.v j) y z) : y < ρ.o j := by
  obtain ⟨hu,hcl⟩ := fresh H hj hn hp
  rw [he]
  rcases hcl with hh|hh
  · rw [leaf_y h hj he hh];exact z_lt_psi _ _ _
  obtain ⟨_,h₂,h₁⟩ := root H.inv (cl_mem_children hj) hu
  exact singleton_y H h hj hh h₂
    (h.higher _ _ _ le_rfl (h.child hj).1 (mem_children (cl_mem_children hj)).2
      (by have := par1_entry_lt h₁;omega) h₁) he

theorem frame_before_last (h : Ready M ρ rk i) (hd : ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a))
    (hot : isOT (ρ.o i) = true) {A : List Nat} (ha : CL M i = A ++ [j])
    (he : ρ.o j = psi (ρ.v j) y z) (hy : y < ρ.o j) :
    isOT (psi (ρ.v i) (t2B (ρ.v i) ρ A) z) = true := by
  have hv := h.sub i h.size (h.rank _ h.size).1
  by_cases hn : t2B (ρ.v i) ρ A = z
  · rw [hn];exact isOT_psi_zz hv
  obtain ⟨hs,hbc⟩ := before_step h ha hd he
  have ho : ρ.o i = psi (ρ.v i) (t2B (ρ.v i) ρ (CL M i)) z :=
    o_cl_loc h.cons h.size hv
      (fun c hc => ⟨(h.child hc).2.2,o_psi_form h.cons (mem_children (cl_mem_children hc)).2⟩) hd
  have hb : y ≤ t2B (ρ.v i) ρ A := by
    rw [he] at hy
    cases hh : t2B (ρ.v i) ρ A with
    | z => contradiction
    | psi a b c =>
      rw [hh] at hbc
      exact (hy.le.trans (hbc (psi a b z) (by simp [summands]))).trans (le_app_self _ c)
  rw [ho,ha,hs,LimitAt,step,if_neg (fun ht => hb.not_gt ht.1),step_add hbc] at hot
  exact psi_ot_prefix hot

#print axioms frame_before_last
end Walk
end Ytosk.Inverse.Extension
