import Inverse.VaultWalkList

/-! # Regularity on the entire domain from two local tests -/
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

def Review := ∀ M p, standard M → p+1 = M.length → Valid (M.take p) →
  ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i → Pairs M p i ∧ Clear M p i

theorem of_review (hr : Review) (H : Data M p) (ho : Valid (M.take p))
    (h : Ready M (valuation M) rk i) : Holds M (valuation M) i := by
  suffices ∀ n j, rk true j = n → Ready M (valuation M) rk j → Holds M (valuation M) j from
    this _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj h'
    have hh : Earlier M (valuation M) rk j := by
      intro d hd hl
      exact (ih _ (hl.trans_eq hj) d rfl ⟨h'.cons,h'.rank,hd,
        fun e he hlt => h'.sub e he (hlt.trans hl),fun e he hlt => h'.out e he (hlt.trans hl)⟩).1
    obtain ⟨hp,hc⟩ := hr M p H.std H.len ho rk j h' hh
    exact holds H h' ho hh hp hc

theorem outside (hi : ¬ i < M.length) : Holds M ρ i := by
  have he : CL M i = [] := List.eq_nil_iff_forall_not_mem.mpr fun j hj => by
    obtain ⟨_,_⟩ := mem_children (cl_mem_children hj);omega
  simp [Holds,he]

theorem valid (hr : Review) (hs : standard M) : Valid M := by
  suffices ∀ n N, standard N → N.length = n → Valid N from this _ _ hs rfl
  intro n
  induction n with
  | zero =>
    intro N _ hn
    exact ⟨⟨⟨fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩,
      fun i hi => by omega⟩,fun i => outside (by omega)⟩
  | succ p ih =>
    intro N hs hn
    have ho := ih _ (Sibling.take hs) (lenT hn.symm)
    have H : Data N p := ⟨hs,hn.symm,ho.1.1⟩
    obtain ⟨rk,hk⟩ := rk_std hs.1 hs.2
    have hc := consistent hs.1 hs.2
    have hg := ready_induction hc hk (fun _ h => parent h (of_review hr H ho h))
    refine ⟨hg,fun i => ?_⟩
    by_cases hi : i < N.length
    · exact of_review hr H ho (rk:=rk) ⟨hc,hk,hi,
        fun d hd _ => hg.1.ot_v _ hd,fun d hd _ => hg.1.ot_o _ hd⟩
    exact outside hi

theorem review_iff : Review ↔ ∀ M, standard M → Valid M := by
  refine ⟨fun h _ hs => valid h hs,?_⟩
  intro h M _ hs _ _ _ i hi _
  have hm := (h M hs).2 i
  refine ⟨(probe_of_parent (parent hi hm) _).1,?_⟩
  intro A j x y hr hx
  obtain ⟨C,he⟩ := hr.frame.pos
  have hb := hm.2 A j C he y hr.output hr.raised
  rcases hx with hx|hx
  · exact hr.large.not_ge (hb.2 x hx.2.2.2.2)
  exact hr.large.not_ge (hb.1 x hx.2.2.1)

#print axioms review_iff
end Walk
end Ytosk.Inverse.Extension

namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

open ThirdRow

theorem complete_of_review (hs : Extension.Walk.Review)
    (ht : ∀ M, residual M → ∀ r L q, RootGap M r L q → Indirect.test M r L q = true) :
    Complete :=
  complete_of_finite_tests (fun _ hm => (Extension.Walk.valid hs hm).1.1) ht

#print axioms complete_of_review
end Ytosk.Inverse.Vault.Sweep
