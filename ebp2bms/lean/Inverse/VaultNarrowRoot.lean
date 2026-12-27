import Inverse.VaultGate

/-! # Remaining cases after the two direct cases and the stable middle case -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

open ThirdRow

def LocallyGood (M : Mat) := Good M ∧ ∀ n, Good (expand M (n+1))

def RootGap (M : Mat) (r L q : Nat) :=
  Case M r L ∧ par M 0 (r+L) = some q ∧ q ≠ r ∧
    par M 0 q = some r ∧ col M (r+L) = bump M q ∧ CL M q = [] ∧ Gate.Missing M r L q

theorem narrow (ob : Obstruction D) (hg : LocallyGood D.1) :
    ∃ r L q, RootGap D.1 r L q ∧ OpenRoot D.1 r := by
  obtain ⟨r,L,h,ho⟩ := isolated ob
    ⟨hg.1,(by rw [← expand_one];exact (hg.2 0).ot_o),fun n => hg.2 (n+2)⟩
  obtain ⟨q,hp⟩ := h.prev
  by_cases he : q = r
  · subst q
    obtain ⟨k,hk⟩ := ho
    exact (hk k le_rfl 0 (Gate.direct h hg.1 hg.2 hp k)).elim
  obtain ⟨hpq,hb,hcl⟩ := h.indirect hp he
  exact ⟨r,L,q,⟨h,hp,he,hpq,hb,hcl,Gate.missing h hp he hg.1 hg.2 ho⟩,ho⟩

theorem complete_of_gaps (hg : ∀ M, residual M → LocallyGood M)
    (hb : ∀ M, residual M → ∀ r L q, RootGap M r L q →
      ∀ k, ∃ n, k ≤ n ∧ ∃ s, Local.Comparison M r n s) : Complete := by
  by_contra hf
  obtain ⟨D,ob,hr,_⟩ := incomplete_iff.mp hf
  obtain ⟨r,L,q,h,k,hk⟩ := narrow ob (hg _ hr)
  obtain ⟨n,hn,s,hs⟩ := hb _ hr r L q h k
  exact hk n hn s hs

theorem complete_of_hidden (hg : ∀ M, standard M → Good M)
    (hs : ∀ M, residual M → UpgSibV M (valuation M))
    (hb : ∀ M, residual M → ∀ r L q, Case M r L → par M 0 (r+L) = some q →
      par M 0 q = some r → col M (r+L) = bump M q → CL M q = [] →
      upg M (q-1) = some q → ¬ Counted M r q →
      ∀ k, ∃ n, k ≤ n ∧ ∃ s, Local.Comparison M r n s) : Complete := by
  apply complete_of_gaps
  · intro M hr
    have h := (eligible_of_mem (List.mem_filter.mp hr.1).1).1
    exact ⟨hg M h,fun n => hg _ (trio.step (⟨M,h⟩ : trio.State) (n+1)).2⟩
  intro M hr r L q h
  obtain ⟨hc,hp,_,hq,hb',he,⟨hu,hn⟩|⟨_,_,_,hne,_⟩⟩ := h
  · exact hb _ hr r L q hc hp hq hb' he hu hn
  exact (hne (hs _ hr)).elim

#print axioms complete_of_hidden
#print axioms narrow
#print axioms complete_of_gaps
end Ytosk.Inverse.Vault.Sweep
