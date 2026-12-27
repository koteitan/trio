import Inverse.VaultWalkRetained

/-! # Requiring the index bound at all steps costs no extra global hypothesis -/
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

theorem clear_of_parent (H : Data M p) (h : Ready M (valuation M) rk i)
    (hp : Parent M (valuation M) i) : Clear M p i := by
  intro A j x y hr hx
  obtain ⟨C,he⟩ := hr.frame.pos
  have hb := hp.1 A j C he _ y hr.output hr.raised
  rcases hx with hx|hx
  · have hm := (mem_children (cl_mem_children hr.old)).2
    rw [lenT H.len] at hm
    have hl := retained H h he hp.2 hm hx.2.1 hr.raised hr.output hx.2.2.2.2 hr.large
    exact hr.large.not_ge (hb.2 hl.ne' x hx.2.2.2.2)
  exact hr.large.not_ge (hb.1 x hx.2.2.1)

theorem review_iff_scan : Review ↔ Scan := by
  constructor
  · exact fun hr => all_sound.mp fun M hs => (valid hr hs).1
  intro hs M p hm hl ho rk i h _
  have hp := scan_iff.mp hs M p hm hl ho.1 rk i h
  exact ⟨(probe_of_parent hp p).1,clear_of_parent ⟨hm,hl,ho.1.1⟩ h hp⟩

theorem regular : Review ↔ ∀ M, standard M → Sound M := review_iff_scan.trans all_sound.symm

#print axioms regular
end Walk
end Ytosk.Inverse.Extension
