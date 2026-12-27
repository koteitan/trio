import Inverse.VaultSeedNest

/-! # Every remaining path has at least three consecutive counted edges -/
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
theorem terminal (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Matching) (hnc : ¬ Counted M r q) (hf : Flat M r q d e)
    (he : CL M e = []) : Seed M r L q := by
  have hs := h.std
  have hg := good _ hs
  obtain ⟨H,_,hv⟩ := lowered h hp hne good hnc
  have gp := good _ H.right.std
  have hq := (rows h hp hne).1
  obtain ⟨hu,hj,hc⟩ := hf.jump hs hg hq (Gate.uncounted h hq hnc).2 he
  have hmq := (value_q h hp hne hg).2
  have hlt := Thin.Proved.Ytosk.qn_vqlt hs.1 hs.2
    (Thin.basic hs hg (rk_std hs.1 hs.2).choose_spec) h.len h.par hp hne
  rw [hmq] at hlt
  have hd := cl_mem_children hf.toFront.mem
  obtain ⟨ha,hl,ha',hl',hr⟩ := H.tip hg gp ht hd (mem_children (cl_mem_children hf.mem)).1
    hj hu hf.next hmq hv (qnS_gt ..) hlt hc
  obtain ⟨A,hA⟩ := hf.last
  obtain ⟨C,hC⟩ := hf.tail
  obtain ⟨hcl,_,hP,_⟩ := short h hp hne hnc
  rw [← hcl,hA] at hP
  have hvd : (valuation M).v r < (valuation M).v d := by
    obtain ⟨_,h₁,h₂,_⟩ := rows h hp hne
    exact (qnS_gt M (valuation M) r L q).trans ((Thin.Proved.Ytosk.qn_vqlt hs.1 hs.2
      (Thin.basic hs hg (rk_std hs.1 hs.2).choose_spec) h.len h.par hp hne).trans_le
        (twins_le (sInvXJ_std hs.1 hs.2).1 (ht M hs) hd hq hf.before h₁ h₂))
  unfold Seed start
  rw [← hcl,hA]
  exact H.nest_route hg gp hA hP hC hf.before hf.next ha hl ha' hl' hvd hr
    (fixes h hp hne hg (ht _ hs) hnc)

theorem deep (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Matching) (hnc : ¬ Counted M r q) (hn : ¬ Seed M r L q) :
    ∃ d e, Flat M r q d e ∧ CL M e ≠ [] := by
  obtain ⟨d,hd⟩ := front h hp hne hnc
  have hq := (rows h hp hne).1
  have hu := (Gate.uncounted h hq hnc).2
  have hg := good _ h.std
  have hne' : CL M d ≠ [] := fun he => hn (linked h hp hne good ht hnc (hd.linked h.std hg hq hu he))
  obtain ⟨e,hf⟩ := hd.flat h.std hg hq hu hne'
  exact ⟨d,e,hf,fun he => hn (terminal h hp hne good ht hnc hf he)⟩

#print axioms terminal
#print axioms deep

end Indirect
end Ytosk.Inverse.ThirdRow

