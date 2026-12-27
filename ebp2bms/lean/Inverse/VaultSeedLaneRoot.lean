import Inverse.VaultSeedLanePass

/-! # Only a rise above the first child's height can remain -/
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



open Extension Extension.Walk
theorem constant (good : ∀ P, standard P → Good3 P (valuation P))
    (ht : Matching) (hnc : ¬ Counted M r q) (hf : Front M r q d)
    (ha : ¬ Ascent M r q d) : Seed M r L q := by
  have hs := h.std
  have hg := good _ hs
  obtain ⟨hq,h₁,h₂,hr⟩ := rows h hp hne
  have hu := (Gate.uncounted h hq hnc).2
  by_cases hn : CL M d = []
  · exact linked h hp hne good ht hnc (hf.linked hs hg hq hu hn)
  obtain ⟨H,hv,hvq⟩ := lowered h hp hne good hnc
  have gp := good _ H.right.std
  obtain ⟨rk,R⟩ := rk_std hs.1 hs.2
  have hR : Ready M (valuation M) rk r :=
    ⟨consistent hs.1 hs.2,R,(Local.source h).size,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩
  have hd := cl_mem_children hf.mem
  have hlt := Thin.Proved.Ytosk.qn_vqlt hs.1 hs.2 (Thin.basic hs hg R) h.len h.par hp hne
  have hmq := (value_q h hp hne hg).2
  have hvs := qnS_gt M (valuation M) r L q
  have hvd := hvs.trans (hlt.trans_le (twins_le (sInvXJ_std hs.1 hs.2).1 (ht M hs) hd hq hf.before h₁ h₂))
  rw [hmq] at hlt
  obtain ⟨A,hA⟩ := hf.last
  obtain ⟨hcl,_,hP,_⟩ := short h hp hne hnc
  rw [← hcl,hA,List.append_assoc,List.singleton_append] at hP
  obtain ⟨e,hf'⟩ := hf.flat hs hg hq hu hn
  obtain ⟨C,hC⟩ := hf'.tail
  have hh := (H.same hC ((H.list hf.before (mem_children hd).1.ne').trans hC) hf'.next).1
  have hc := of_decide_eq_true (List.mem_filter.mp hf.mem).2
  have hl := (R _ hR.size).2.1 d hd hc.1 hc.2
  obtain ⟨_,he⟩ := H.lane hg gp ht hR hq hu hmq hvq hvs hlt hvd hh ha hn hf.lane hl hn
  have hf₀ := fixes h hp hne hg (ht _ hs) hnc
  have hh' := (H.stage hg gp hA hP hf.before hvd hvd.le rfl hh he).2
  unfold Seed Indirect.start input
  unfold input at hf₀
  rw [← hcl,hA]
  unfold acc at hh'
  rw [hv] at hh'
  rw [hA] at hf₀
  exact hh' hf₀

#print axioms constant

end Indirect
end Ytosk.Inverse.ThirdRow

