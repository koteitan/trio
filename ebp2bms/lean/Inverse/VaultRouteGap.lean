import Inverse.VaultIndirectTest
import Inverse.VaultNarrowRoot

/-! # Only two matrices are needed to test each residual row-two comparison -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


open ThirdRow

theorem missed_route (ob : Obstruction D) (hg : LocallyGood D.1) :
    ∃ r L q, RootGap D.1 r L q ∧ Indirect.test D.1 r L q = false ∧ OpenRoot D.1 r := by
  obtain ⟨r,L,q,hg',hx⟩ := narrow ob hg
  refine ⟨r,L,q,hg',Bool.eq_false_iff.mpr ?_,hx⟩
  intro ht
  obtain ⟨k,hk⟩ := hx
  exact hk k le_rfl 0 (Indirect.comparison hg'.1 hg'.2.1 hg'.2.2.1 hg.1 (fun j => hg.2 (j+1)) ht k)

def RouteGap (M : Mat) (r L q : Nat) :=
  RootGap M r L q ∧ Indirect.test M r L q = false

theorem complete_of_routes (hg : ∀ M, residual M → LocallyGood M)
    (hb : ∀ M, residual M → ∀ r L q, RouteGap M r L q →
      ∀ k, ∃ n, k ≤ n ∧ ∃ s, Local.Comparison M r n s) : Complete := by
  by_contra hf
  obtain ⟨D,ob,hr,_⟩ := incomplete_iff.mp hf
  obtain ⟨r,L,q,h,ht,k,hk⟩ := missed_route ob (hg _ hr)
  obtain ⟨n,hn,s,hs⟩ := hb _ hr r L q ⟨h,ht⟩ k
  exact hk n hn s hs

theorem complete_of_finite_tests (hg : ∀ M, standard M → Good M)
    (ht : ∀ M, residual M → ∀ r L q, RootGap M r L q → Indirect.test M r L q = true) :
    Complete := by
  apply complete_of_routes
  · intro M hr
    have hs := (eligible_of_mem (List.mem_filter.mp hr.1).1).1
    exact ⟨hg M hs,fun n => hg _ (trio.step (⟨M,hs⟩ : trio.State) (n+1)).2⟩
  intro M hr r L q hh
  exact (Bool.false_ne_true (hh.2.symm.trans (ht _ hr _ _ _ hh.1))).elim

#print axioms missed_route
#print axioms complete_of_routes
#print axioms complete_of_finite_tests
end Ytosk.Inverse.Vault.Sweep
