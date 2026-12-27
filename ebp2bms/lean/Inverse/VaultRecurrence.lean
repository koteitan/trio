import Inverse.VaultThirdCases
import Inverse.VaultThirdUnconditional
import Inverse.VaultWeightedFormula

/-! # All three types of expansion on fixed finite matrices -/
namespace Ytosk.Inverse.Recurrence
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

def atRow (M : Mat) (row r L n : Nat) : T :=
  if row = 0 then Horizontal.Weighted.value M r L n
  else if row = 1 then Pivot.read M 0 ((Pivot.read M r)^[n] (Pivot.seed M r))
  else Pivot.read (ThirdRow.lower M) 0 (ThirdRow.Block.fold M r L (n+1)
    ((valuation (expand M 2)).v (r+L)))

def sequence (M : Mat) (n : Nat) :=
  let p := M.length-1
  let t := TRIO.srow M p
  match par M t p with
  | none => z
  | some r => atRow M t r (p-r) n

theorem formula (hs : standard M) (ha : Atomic M)
    (hz : col M (M.length-1) ≠ (0,0,0)) (hf : col M (M.length-1) ≠ (1,0,0)) (n : Nat) :
    evaluate (expand M (n+3)) = sequence M n := by
  have hX := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨r,hr⟩ := parLast_of hX.e00 hX.r01 hX.r12 hz
  have hl := par_lt _ _ _ _ hr
  let L := M.length-1-r
  have hp : 0 < L := by unfold L;omega
  have ht : r+L+1 = M.length := by unfold L;omega
  have he : M.length-1 = r+L := by omega
  unfold sequence
  dsimp only
  rw [hr]
  change evaluate _ = atRow M (TRIO.srow M _) r L n
  rw [he] at hr hz hf ⊢
  by_cases h₂ : entry M 2 (r+L) = 0
  · by_cases h₁ : entry M 1 (r+L) = 0
    · have hrow : TRIO.srow M (r+L) = 0 := by rw [TRIO.srow,← entry_eq,← entry_eq,h₂,h₁];rfl
      rw [hrow] at hr ⊢
      have h : Horizontal.Weighted.Case M r L := ⟨hs,ht,hp,hr,h₁⟩
      have hpos : 0 < r := by
        by_contra! hh
        have hh' := hX.r0p _ _ hr
        apply hf
        rw [col_eq_entries,hh',h₁,h₂,Nat.eq_zero_of_le_zero hh,hX.e00]
      exact h.formula ha hpos n
    have hrow : TRIO.srow M (r+L) = 1 := by
      rw [TRIO.srow,← entry_eq,← entry_eq,h₂];split_ifs <;> omega
    rw [hrow] at hr ⊢
    have hx := anc0_e0_lt (anc0_of_par M 1 _ _ hr) (by omega)
    have h : Pivot.Case M r L (entry M 0 (r+L) - entry M 0 r) :=
      ⟨hs,ht,hp,by omega,hr,h₂⟩
    exact h.orbit ha n
  have hrow : TRIO.srow M (r+L) = 2 := by
    rw [TRIO.srow,← entry_eq];split_ifs <;> omega
  rw [hrow] at hr ⊢
  have h : ThirdRow.Case M r L := ⟨hs,ht,hp,hr⟩
  exact ThirdRow.Block.formula h ha (n+1)

theorem large (hs : standard M) (h : Fixed.Large M) (n : Nat) :
    evaluate (expand M (n+3)) = sequence M n :=
  formula hs h.atomic h.last (h.free _ (by have := h.length;omega)) n

#print axioms formula
end Ytosk.Inverse.Recurrence
