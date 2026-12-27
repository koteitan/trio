import Inverse.VaultWalkRisk

/-! # A new excessive component lies in exactly one of two locations -/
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

def InIndex (M : Mat) (p i j : Nat) (x : T) :=
  (valuation (M.take p)).v j < (valuation M).v j ∧
  topped (M.take p) j = true ∧ upg M (j-1) ≠ some j ∧
  (entry M 2 j ≠ 0 ∨ upg M j ≠ none) ∧ x ∈ comps ((valuation M).v i) ((valuation M).v j)

def InArgument (M : Mat) (p i j : Nat) (x y : T) :=
  (valuation (M.take p)).v j = (valuation M).v j ∧ topped (M.take p) j = false ∧
  x ∈ comps ((valuation M).v i) y ∧ x ∉ comps ((valuation M).v j) y ∧
  x ∉ comps ((valuation M).v i) ((valuation M).v j) ∧
  ∀ w, (valuation (M.take p)).o j = psi ((valuation M).v j) w z →
    x ∉ comps ((valuation M).v i) w

theorem simple (h : Ready M ρ rk i) (hj : j ∈ CL M i) (he : entry M 2 j = 0)
    (hu : upg M j = none) (hx : x ∈ comps (ρ.v i) (ρ.v j)) : x = z := by
  have hm := (mem_children (cl_mem_children hj)).2
  have hv := h.parent_ot hj
  rw [(h.cons j hm).2,vRhs,if_pos he,hu] at hx
  split at hx
  · contradiction
  change x ∈ comps _ (sf (add _ one)) at hx
  rw [sf_ot (isOT_add hv isOT_one)] at hx
  rcases comps_add _ _ _ _ hx with hx|hx
  · rw [comps_nil_of_le hv (h.ancestor (mem_children_iff.mp (cl_mem_children hj)).2)] at hx
    contradiction
  by_cases hz : lt z (ρ.v i) = true <;> simp [one,comps,hz] at hx
  exact hx


open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


theorem split_risk (hh : Earlier M (valuation M) rk i) (ho : Valid (M.take p))
    {A : List Nat} (hr : Risk M p i A j x y)
    (hx : x ∈ comps ((valuation M).v i) y ∨ x ∈ comps ((valuation M).v i) ((valuation M).v j)) :
    InIndex M p i j x ∨ InArgument M p i j x y := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have hjp := (mem_children (cl_mem_children hr.old)).2
  rw [lenT H.len] at hjp
  have hm := (h.child hj).2.2
  rw [hr.output] at hm
  have hl := hr.large.not_ge
  have ht (ht : topped (M.take p) j = true) : x ∈ comps ((valuation M).v i) ((valuation M).v j) := by
    rcases hx with hx|hx
    · exact (top_arg H h hj hjp ht hr.output hx).resolve_left (fun hx => hl (hx.trans (one_le hm)))
    exact hx
  rcases lt_or_eq_of_le ((grow H h hh hjp).2 (h.child hj).1) with hv|hv
  · left
    have hc : ChgX M p false j := by
      by_contra hn;exact hv.ne ((H.agree hjp).2 hn).symm
    have I := H.inv
    have ht' := ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hjp).1
    have hg := ht ht'
    refine ⟨hv,ht',?_,?_,hg⟩
    · intro hu
      have hd := hr.frame.order
      rw [he,List.map_append] at hd
      have hf := stored h (sInvXJ_std H.std.1 H.std.2).1 hh he hu (List.pairwise_append.mp hd).1 hg
      exact hl ((comps_lt hr.frame.ot x hf).le.trans (lt_step hm z).le)
    by_contra! hn
    exact hl (by rw [simple h hj hn.1 hn.2 hg];exact z_le _)
  right
  have hb := advance H h hh he hr.old ho hr.output hv hr.raised
  have hg := fun he => hl (hb.1 x he)
  refine ⟨hv,Bool.eq_false_iff.mpr (fun he => hg (ht he)),hx.resolve_right hg,?_,hg,
    fun w hw he => hl (hb.2 w hw x he)⟩
  intro hx
  have hbc := (before_step h he hr.frame.order hr.output).2
  exact hl ((comps_lt hm x hx).le.trans (y_le_step hm hbc hr.raised.not_gt))

#print axioms split_risk
end Walk
end Ytosk.Inverse.Extension
