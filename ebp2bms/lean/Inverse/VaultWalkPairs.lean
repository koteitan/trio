import Inverse.VaultWalkTwins

/-! # Only ties with a growing old child need an argument comparison -/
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

def Ties (M : Mat) (p i : Nat) :=
  ∀ A d j C, CL M i = A ++ d::j::C → j < p → C.length ≤ 1 → j ∈ CL (M.take p) i →
    ChgX M p true j → (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j → (valuation M).v d = (valuation M).v j →
    upg M j ≠ some (j+1) → CL M j ≠ [] →
    ∀ y w, (valuation M).o j = psi ((valuation M).v j) y z → (valuation M).o d = psi ((valuation M).v d) w z → y ≤ w

theorem pairs (H : Data M p) (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (ht : Twins M (valuation M)) (heq : Ties M p i) : Pairs M p i := by
  intro A d j C he hc hi
  have hd : d ∈ CL M i := by simp [he]
  have hj : j ∈ CL M i := by simp [he]
  have hs := cl_sorted M i
  rw [he] at hs
  have hdj := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 j (by simp)
  have hv := subs h H.std ht hd hj hdj
  rcases hc with ⟨hjp,⟨_,hp,hn⟩|⟨hC,hm,hx,_⟩⟩
  · exact fresh_pair H h hh he hn hp hv
  obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hj)).2
  obtain ⟨w,hw⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hd)).2
  rw [sf_ot (h.child hj).2.1] at hy
  rw [sf_ot (h.child hd).2.1] at hw
  rw [hy,hw]
  rcases lt_or_eq_of_le hv with hl|hl
  · exact (psi_lt_psi_z_iff.mpr (.inl hl)).le
  rw [hl]
  apply psi_le_psi_arg
  by_cases hn : CL M j = []
  · rw [leaf_y h hj hy hn];exact z_le _
  have hu : upg M j ≠ some (j+1) := fun he => hn (forward H.std (cl_mem_children hj) he).2
  have hcol := of_not_not fun he => (different h H.std hd hj hdj hu he).ne hl
  exact heq A d j C he hjp hC hm hx (hi hm) hcol hl.symm hu hn y w hy hw

#print axioms pairs
end Walk
end Ytosk.Inverse.Extension

