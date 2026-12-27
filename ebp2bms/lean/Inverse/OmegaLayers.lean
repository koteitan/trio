import Inverse.OmegaWithin

/-! # Exact matrix intervals detected by the active path bound -/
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

def wall := state (next omegaIndex)

theorem layer_std (n : Nat) : Principal.standard (base n) := by
  cases n with
  | zero => exact Locate.accepts_iff.mp (by decide)
  | succ n =>
    rw [← OmegaTower.row_eq]
    exact (trio.step wall (n+1)).2

def layer (n : Nat) : trio.State := ⟨base n,layer_std n⟩

theorem vertebra (hj : j ≤ n) :
    col (base n) (j+1) = (j+1,1,if j = 0 then 1 else 0) := by
  have h := spine hj 0 0
  rw [OmegaTower.cap,← col_take _ (by simp;omega : j+1 < (base n).length),List.take_left] at h
  exact h

theorem parent (hj : j ≤ n) : par (base n) 0 (j+1) = some j := by
  have h := OmegaTower.north hj 0 0
  rw [OmegaTower.cap,← par_take _ _ _ (by simp;omega : j+1 < (base n).length),List.take_left] at h
  exact h

theorem origin (hj : j ≤ n) : par (base n) 1 (j+1) = some 0 := by
  have h := OmegaTower.one_parent hj 0 0
  rw [OmegaTower.cap,← par_take _ _ _ (by simp;omega : j+1 < (base n).length),List.take_left] at h
  exact h

theorem short (n : Nat) : ¬ Fits (base n) n := by
  rintro ⟨f,h⟩
  have hf : ∀ i ≤ n, 0 < f (i+1) ∧ f (i+1)+i ≤ n := by
    intro i hi
    induction i with
    | zero =>
      exact ⟨h.start (by simp) rfl,h.le 1⟩
    | succ i ih =>
      obtain ⟨hp,hl⟩ := ih (by omega)
      have he := h.edge (by simp;omega) (parent hi) hp (by
        rw [e1_of_col (vertebra hi), e1_of_col (vertebra (by omega : i ≤ n))])
      omega
  have := hf n le_rfl
  omega

def fuel (n i : Nat) := if i = 0 then 0 else n+1-i

theorem trimmed (n : Nat) : Track ((base n).take (0+(n+1))) n (fuel n) := by
  rw [Nat.zero_add]
  refine ⟨fun i => by unfold fuel;split <;> omega,?_,?_⟩
  · intro i hi he
    rw [List.length_take,len] at hi
    rw [entry_take _ _ (by omega)] at he
    cases i with
    | zero => exact absurd he (by change (0:Nat) ≠ 1;decide)
    | succ i => unfold fuel;split <;> omega
  intro i j hj hp hf
  rw [List.length_take,len] at hj
  have hi := par_lt _ _ _ _ hp
  rw [par_take _ _ _ (by omega)] at hp
  rw [entry_take _ _ (by omega),entry_take _ _ (by omega),entry_take _ _ (by omega)]
  obtain _|i := i
  · simp [fuel] at hf
  obtain _|j := j
  · omega
  rw [parent (by omega)] at hp
  cases hp
  rw [e1_of_col (vertebra (by omega)),e1_of_col (vertebra (by omega)),e2_of_col (vertebra (by omega))]
  simp [fuel];omega

theorem expanded (n k : Nat) : Fits (expand (base n) k) n := by
  let M := base n
  have hl : M.length = n+2 := len _
  have hp : par M 1 (n+1) = some 0 := origin le_rfl
  have ht : TRIO.srow M (n+1) = if n = 0 then 2 else 1 := by
    simp only [TRIO.srow,← entry_eq,e1_of_col (vertebra (le_refl n)),e2_of_col (vertebra (le_refl n)),M]
    split <;> simp
  have hg : par M (TRIO.srow M (M.length-1)) (M.length-1) = some 0 := by
    rw [hl,show n+2-1 = n+1 by omega,ht]
    split
    · subst n;rfl
    · exact hp
  rw [expand_eq_gexp M k (by omega) (by
    rw [hl,show n+2-1 = n+1 by omega,← entry_eq]
    have he : entry M 0 (n+1) = n+1 := e0_of_col (vertebra le_rfl)
    omega) hg,hl,show n+2-1 = n+1 by omega,Nat.sub_zero]
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [gexp_n0]
    exact ⟨fuel n,by simpa using (trimmed n).take 0⟩
  refine ⟨_,copied (by omega) (by omega) (by rw [Nat.zero_add];exact anc0_of_par _ _ _ _ hp)
    hk (trimmed n) (.inr ?_)⟩
  rw [Nat.zero_add]
  refine ⟨?_,hp,rfl,?_,fun _ _ _ => rfl⟩
  · have he : entry M 0 0 = 0 := rfl
    rw [if_pos (by rw [ht];split <;> omega),← entry_eq,← entry_eq,he,Nat.zero_add,Nat.sub_zero]
  · by_cases hh : n = 0
    · subst n;right;rfl
    left;rw [ht,if_neg hh,if_neg (by decide)]


theorem fits_iff : Fits A.1 n ↔ rank A < rank (layer n) := by
  constructor
  · intro h
    by_contra! hh
    apply short n
    rcases hh.eq_or_lt with he|he
    · rw [← Common.injective he] at h; exact h
    exact h.down (BMRank.rank_lt_iff.mp he).to_reflTransGen
  intro h
  cases BMRank.rank_lt_iff.mp h with
  | single hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact expanded n k
  | tail he hr =>
    obtain ⟨_,k,rfl⟩ := hr
    exact Fits.down (expanded n k) he.to_reflTransGen

theorem increasing : StrictMono fun n => rank (layer n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  refine BMRank.decrease ⟨?_,1,?_⟩
  · change base (n+1) ≠ []
    simp [OmegaTower.base]
  apply Subtype.ext
  change base n = expand (base (n+1)) 1
  rw [OmegaTower.append,OmegaTower.cap]
  rw [expand_one,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,List.take_left]

theorem layer_lt (n : Nat) : rank (layer n) < rank wall := by
  apply lt_trans (increasing (Nat.lt_succ_self n))
  exact BMRank.decrease ⟨(by decide : wall.1 ≠ []),n+1,Subtype.ext (OmegaTower.row_eq n).symm⟩

theorem safe_iff : Safe A.1 ↔ rank A < rank wall := by
  constructor
  · rintro ⟨m,h⟩
    exact (fits_iff.mp h).trans (layer_lt m)
  intro h
  rw [BMRank.eqn wall (by decide),Ordinal.lt_iSup_iff] at h
  obtain ⟨k,hk⟩ := h
  rw [Order.lt_succ_iff] at hk
  cases k with
  | zero =>
    refine ⟨1,fits_iff.mpr (hk.trans_lt ?_)⟩
    exact Peel.lex.mpr (Search.lex_iff.mp (by decide : Search.lex (trio.step wall 0).1
      (layer 1).1 = true))
  | succ n =>
    rw [show trio.step wall (n+1) = layer (n+1) from Subtype.ext (OmegaTower.row_eq n)] at hk
    exact ⟨n+2,fits_iff.mpr (hk.trans_lt (increasing (by omega : n+1 < n+2)))⟩

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.fits_iff
#print axioms Ytosk.Inverse.Index.Strip.safe_iff
