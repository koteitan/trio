import Inverse.OmegaProtection

/-! # Exact structural characterization below the matrices for T(omega,n+1) -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)
open OmegaTower (top matrixAt)

theorem size (n : Nat) : (top n).length = n+4 := by
  change (base (n+1) ++ [(1,1,1)]).length = _
  simp

theorem last (n : Nat) : col (top n) (n+3) = (1,1,1) := by
  rw [show n+3 = (base (n+1)).length by simp]
  exact Blocks.col_right _ [(1,1,1)] 0

theorem stem (hj : j ≤ n+1) :
    col (top n) (j+1) = (j+1,1,if j = 0 then 1 else 0) := by
  change col (base (n+1) ++ [(1,1,1)]) _ = _
  rw [← col_take _ (show j+1 < (base (n+1)).length by simp;omega),List.take_left]
  exact vertebra hj

theorem chain (hj : j ≤ n+1) : par (top n) 0 (j+1) = some j := by
  change par (base (n+1) ++ [(1,1,1)]) _ _ = _
  rw [← par_take _ _ _ (show j+1 < (base (n+1)).length by simp;omega),List.take_left]
  exact parent hj

theorem rewind (n : Nat) : par (top n) 0 (n+3) = some 0 := by
  rw [par0_spec,e0_of_col (last _),show entry (top n) 0 0 = 0 from rfl]
  refine ⟨by omega,by omega,?_⟩
  rintro (_|i) hi hl
  · omega
  rw [e0_of_col (stem (by omega))];omega

theorem end_upgrade (n : Nat) : upg (top n) (n+2) = some (n+3) := by
  have he : col (top n) (n+2) = (n+2,1,0) := by simpa using stem (le_refl (n+1))
  have hp : par (top n) 1 (n+2) = some 0 := by
    change par (base (n+1) ++ [(1,1,1)]) _ _ = _
    rw [← par_take _ _ _ (show n+2 < (base (n+1)).length by simp),List.take_left]
    exact origin le_rfl
  have hq : par (top n) 1 (n+3) = some 0 := by
    rw [par,rewind,climb,if_pos (by rw [e1_of_col (last _)];exact of_decide_eq_true rfl)]
  rw [upg,e1_of_col he,e2_of_col he,size,if_neg (by omega),hp]
  exact if_pos ⟨hq,last _⟩

def reserve (n i : Nat) := if i = n+3 then 2 else fuel (n+2) i

theorem marked (n : Nat) : Track (top n) (n+2) (reserve n) := by
  refine ⟨fun i => by unfold reserve fuel;split_ifs <;> omega,?_,?_⟩
  · intro i hi he
    rw [size] at hi
    have hh : i ≠ 0 := by intro h;subst i;contradiction
    unfold reserve fuel;split_ifs <;> omega
  intro i j hj hp hf
  rw [size] at hj
  have hi := par_lt _ _ _ _ hp
  have hn : i ≠ 0 := by intro h;subst i;simp [reserve,fuel] at hf
  by_cases hh : j = n+3
  · rw [hh,rewind] at hp;simp_all
  obtain _|j := j
  · omega
  rw [chain (by omega)] at hp
  cases hp
  obtain _|i := i
  · contradiction
  rw [e1_of_col (stem (by omega : i+1 ≤ n+1)),e2_of_col (stem (by omega : i+1 ≤ n+1))]
  rw [e1_of_col (stem (by omega : i ≤ n+1))]
  simp [reserve,fuel];split_ifs <;> omega

theorem loose (n : Nat) : Loose (top n) (reserve n) := by
  intro i hi hf
  rw [size] at hi
  have he : i = n+2 := by unfold reserve fuel at hf;split_ifs at hf <;> omega
  rw [he,end_upgrade,e2_of_col (stem (le_refl (n+1)))]
  simp [size];omega

theorem bad (n : Nat) : ¬ Short (top n) (n+2) := by
  rintro ⟨f,h,hq⟩
  have hf : ∀ i ≤ n+1, 0 < f (i+1) ∧ f (i+1)+i ≤ n+2 := by
    intro i hi
    induction i with
    | zero => exact ⟨h.start (by rw [size];omega) rfl,h.le 1⟩
    | succ i ih =>
      obtain ⟨hp,hl⟩ := ih (by omega)
      have he := h.edge (by rw [size];omega) (chain hi) hp (by
        rw [e1_of_col (stem hi), e1_of_col (stem (by omega : i ≤ n+1))])
      omega
  have := hf (n+1) le_rfl
  exact hq (n+1+1) (by rw [size];omega) (by omega) (.inr ⟨_,end_upgrade _⟩)

theorem short_iff : Short A.1 (n+2) ↔ rank A < rank (matrixAt n) := by
  constructor
  · intro h
    by_contra! hh
    apply bad n
    rcases hh.eq_or_lt with he|he
    · rw [← Common.injective he] at h; exact h
    exact h.down (BMRank.rank_lt_iff.mp he).to_reflTransGen
  intro h
  obtain ⟨hs,hJ⟩ := sInvXJ_std (matrixAt n).2.1 (matrixAt n).2.2
  cases BMRank.rank_lt_iff.mp h with
  | single hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact (loose n).expand (marked n) hs hJ k
  | tail he hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact Short.down ((loose n).expand (marked n) hs hJ k) he.to_reflTransGen

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.short_iff
