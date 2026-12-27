import Inverse.VaultUpperRow

/-! # Under Good3 every first failure is confined to the row-two copy root -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}

variable {r L : Nat}

def Good (M : Mat) := Good3 M (valuation M)
def Regular (M : Mat) :=
  Good M ∧ Truncation.Outputs (M.take (M.length-1)) ∧ ∀ n, Good (expand M (n+3))

def OpenRoot (M : Mat) (r : Nat) :=
  ∃ k, ∀ n, k ≤ n → ∀ s, ¬ ThirdRow.Local.Comparison M r n s

theorem isolated (ob : Obstruction D) (hv : Regular D.1) :
    ∃ r L, ThirdRow.Case D.1 r L ∧ OpenRoot D.1 r := by
  obtain ⟨k,hk⟩ := obstruction_misses ob
  have hs := D.2
  have hlg := ob.large
  obtain ⟨hg,ho,hn⟩ := hv
  have hz := hlg.last
  have ha := hlg.atomic
  have hf := hlg.free (D.1.length-1) (by have := hlg.length;omega)
  have hX := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨r,hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  have hl := par_lt _ _ _ _ hr
  let L := D.1.length-1-r
  have hp : 0 < L := by unfold L;omega
  have ht : r+L+1 = D.1.length := by unfold L;omega
  have he : D.1.length-1 = r+L := by omega
  rw [he] at hr hz hf ho
  by_cases h₂ : entry D.1 2 (r+L) = 0
  · by_cases h₁ : entry D.1 1 (r+L) = 0
    · have hrow : TRIO.srow D.1 (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,h₂,h₁];rfl
      rw [hrow] at hr
      have h : Horizontal.Case D.1 r L := ⟨hs,ht,hp,hr,h₁,hg⟩
      have hpos : 0 < r := by
        by_contra! hh
        have hh' := hX.r0p _ _ hr
        apply hf
        rw [col_eq_entries,hh',h₁,h₂,Nat.eq_zero_of_le_zero hh,hX.e00]
      exact (hk (k+1) (by omega) _ (Horizontal.Local.sandwich h ha hpos ho k (hn k))).elim
    have hrow : TRIO.srow D.1 (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,h₂];split_ifs <;> omega
    rw [hrow] at hr
    have hx := anc0_e0_lt (anc0_of_par D.1 1 _ _ hr) (by omega)
    have h : Pivot.Case D.1 r L (entry D.1 0 (r+L) - entry D.1 0 r) :=
      ⟨hs,ht,hp,by omega,hr,h₂⟩
    exact (hk k le_rfl _ (Pivot.Local.sandwich h ha hg ho k (fun m _ => (hn m).ot_o))).elim
  have hrow : TRIO.srow D.1 (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr
  have h : ThirdRow.Case D.1 r L := ⟨hs,ht,hp,hr⟩
  exact ⟨r,L,h,k,fun n hnk s hc => hk (n+1) (by omega) _
    (ThirdRow.Local.sandwich h ha hg (hn (s+n)).ot_o hc)⟩

theorem regular_of (hg : ∀ M, standard M → Good M) (hs : standard M) : Regular M :=
  ⟨hg M hs,(hg _ (Sibling.take hs)).ot_o,fun n =>
    hg _ (trio.step (⟨_,hs⟩ : trio.State) (n+3)).2⟩

theorem alternative (hf : ¬ Complete) :
    (∃ M, standard M ∧ ¬ Good M) ∨
    ∃ D, Obstruction D ∧ residual D.1 ∧ ∃ r L, ThirdRow.Case D.1 r L ∧ OpenRoot D.1 r := by
  by_cases hg : ∀ M, standard M → Good M
  · obtain ⟨D,ob,hr,_⟩ := incomplete_iff.mp hf
    exact .inr ⟨D,ob,hr,isolated ob (regular_of hg D.2)⟩
  push Not at hg
  exact .inl hg

theorem complete_of_regular
    (hg : ∀ M, residual M → Regular M)
    (h₂ : ∀ M, residual M → ∀ r L, ThirdRow.Case M r L →
      ∀ k, ∃ n, k ≤ n ∧ ∃ s, ThirdRow.Local.Comparison M r n s) : Complete := by
  by_contra hf
  obtain ⟨D,ob,hr,_⟩ := incomplete_iff.mp hf
  obtain ⟨r,L,h,k,hk⟩ := isolated ob (hg _ hr)
  obtain ⟨n,hn,s,hs⟩ := h₂ _ hr r L h k
  exact hk n hn s hs

theorem complete_of_good
    (hg : ∀ M, standard M → Good M)
    (h₂ : ∀ M, residual M → ∀ r L, ThirdRow.Case M r L →
      ∀ k, ∃ n, k ≤ n ∧ ∃ s, ThirdRow.Local.Comparison M r n s) : Complete :=
  complete_of_regular (fun _ hr => regular_of hg (eligible_of_mem (List.mem_filter.mp hr.1).1).1) h₂

#print axioms isolated
#print axioms alternative
#print axioms complete_of_regular
#print axioms complete_of_good
end Ytosk.Inverse.Vault.Sweep
