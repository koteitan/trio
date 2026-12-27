import Inverse.VaultSeedContext

/-! # Visibility is inherited by every last counted child before q -/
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


theorem Context.vis (hi : Line M r q d i) (hl : rk true i < rk true r) : (valuation M).v r < (valuation M).v i := by
  exact strict_guard H.ready hi.branch.guard.2 hi.seen.1.1.ne'
    ((H.ready.rank i hi.branch.guard.2.2.1).1.trans hl)

theorem Line.less (hi : Line M r q d i) (hj : j ∈ children M i) : j < q := by
  have ha := hi.branch.under.trans (anc0_of_child hj)
  by_contra! hn
  have hh := anc_between ha q H.front.before.le hn
  exact (mem_children (cl_mem_children H.front.mem)).1.not_ge
    (anc0_par hh H.front.before.ne H.rootL).le

theorem Context.kid (hi : Line M r q d i) (hl : rk true i < rk true r)
    (hj : j ∈ CL M i) : Seen M r q j := by
  have hm := cl_mem_children hj
  have h₁ := (mem_children hm).1
  have hc := (of_decide_eq_true (List.mem_filter.mp hj).2).1
  have hp := (mem_children_iff.mp hm).2
  refine ⟨⟨hi.seen.1.1.trans h₁,Line.less H hi hm,?_⟩,?_⟩
  · intro a ha han hn
    have hai := anc0_par han hn hp
    by_cases he : a = i
    · subst a;exact H.vis hi hl
    exact hi.seen.1.2.2 a ha hai he
  intro a he;rw [hp] at he;cases he;exact hc

theorem Context.down (hi : Line M r q d i) (hl : rk true i < rk true r)
    (hn : CL M i ≠ []) :
    ∃ j C, CL M i = C ++ [j] ∧ Line M r q d j ∧ rk true j < rk true i := by
  rcases hi.walk.cases_head with he|⟨f,hf,hp⟩
  · cases he
  have hr := decreases H.ready.rank hf
  cases hf with
  | uncounted => contradiction
  | @counted _ j C _ hc =>
    have hj : j ∈ CL M i := by simp [hc]
    have he := H.kid hi hl hj
    have hh := end_guard H.ready H.left.inv (Extension.Walk.root H.left.inv H.qmem H.jump).1
      hp (hr.trans hl) H.guard
    have hn : i = d → col M j ≠ bump M d := by
      rintro rfl;exact (of_decide_eq_true (List.mem_filter.mp hj).2).1
    exact ⟨j,C,hc,⟨hi.branch.child (cl_mem_children hj) hn (hh.rise he.1.1.ne'),hp,he⟩,hr⟩

#print axioms Context.down

end Indirect
end Ytosk.Inverse.ThirdRow

