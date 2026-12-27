import Inverse.VaultSeedEndBump

/-! # An upgrade at a high terminal stays strictly above the initial height -/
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


theorem Context.highEnd (hi : Line M r q d i)
    (hh : entry M 1 d < entry M 1 i) (he : CL M i = [])
    (hl : rk true i < rk true r) (ih : EarlierAnswers M P r q d G rk (rk true i)) :
    TipRoute M P r i G := by
  have hw := skip he hi.walk
  have hm := hi.branch.guard.2.2.1
  have hr := (H.ready.rank i hm).1
  by_cases hz : entry M 2 i = 0
  · rcases hw.cases_head with h|⟨f,hf,hg⟩
    · cases h;exact (hi.seen.1.2.1.ne rfl).elim
    have hr' := (decreases H.ready.rank hf).trans hr
    cases hf with
    | bump => contradiction
    | @upgrade _ j _ h₁ _ hu =>
      obtain ⟨m,hp,hj,hj₁,_⟩ := upg_facts hu
      have hne : d ≠ i := by intro h;subst i;exact lt_irrefl _ hh
      obtain ⟨m',hm',_,ha⟩ := par1_near hi.branch.under hne hh
      rw [hp] at hm';cases hm'
      have hmB := hi.branch.above (cl_mem_children H.front.mem) ha (anc0_of_par M 1 _ _ hp)
      have hjm := mem_children_iff.mpr ⟨upg_lt hm hu,hj⟩
      have hj₂ : entry M 2 j ≠ 0 := by
        obtain ⟨_,_,_,hc,_⟩ := upg_spec hu
        rw [e2_of_col hc];omega
      have hjB : Extension.Walk.Branch M r d j := by
        apply hmB.child hjm
        · intro _ he;have := e1_of_col he;omega
        have := H.front.one;omega
      have hq := par_lt _ _ _ _ H.parL
      have hip := hi.seen.1.2.1.trans hq
      have hip' : i+1 < p := by have := hi.seen.1.2.1;omega
      have hu' : upg P i = some j := by
        rw [← upg_take P hip',H.common,upg_take M hip',hu]
      have hc := consistent H.right.std.1 H.right.std.2
      have hmP : i < P.length := by have := H.right.len;omega
      have hv := v_upg_eq hc hmP (by rwa [H.row hip]) (by rwa [H.row hip]) hu'
        (vOpt_ot H.rightGood hmP) (fun _ _ _ _ he => H.rightGood.ot_o _ (mem_children he).2)
      unfold TipRoute
      rw [upgraded H.ready hm (hr.trans hl) h₁ hz hu,hv]
      exact H.highBump hjB (by omega) hj₂ hg hr' hl ih
  exact H.highBump hi.branch hh hz hw hr hl ih

#print axioms Context.highEnd

end Indirect
end Ytosk.Inverse.ThirdRow

