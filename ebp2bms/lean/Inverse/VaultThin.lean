import Inverse.VaultCountedBounds
import Ytosk.V3ALbUTop

/-! # A smaller interface for row-two proofs
The input provides only structural facts, consistency, Good3, rank and the
one-column deletion estimates. In particular it carries no frame conditions.
-/
namespace Ytosk.Inverse.Thin
open T V3Main Forest
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}

structure Basic (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop where
  r0p : R0P M
  z2 : Z2 M
  sd : SibDec M
  z1 : Z1C M
  uat : UAT M
  uab : UAB M
  r12 : R12 M
  be : BumpE2 M
  r01 : R01 M
  e00 : entry M 0 0 = 0
  cons : Cons M ρ
  good : Good3 M ρ
  rank : Rk M rk

def OutLe (ρ τ : Valn) (i : Nat) := τ.o i ≤ ρ.o i
def SubLe (_M : Mat) (ρ τ : Valn) (i : Nat) := τ.v i ≤ ρ.v i

def Erased (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop :=
  ∀ x, x+1 = M.length → Good3 (M.take x) (drop1 M x rk) ∧
    ∀ i, i < x → OutLe ρ (drop1 M x rk) i ∧ SubLe M ρ (drop1 M x rk) i

structure Context (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) : Prop where
  drop : 2 ≤ M.length → Erased M ρ rk

theorem erase (I : Basic M ρ rk) (D : Erased M ρ rk) {x : Nat} (hx : x+1=M.length) :
    Cons (M.take x) (drop1 M x rk) ∧ Rk (M.take x) rk ∧
    Good3 (M.take x) (drop1 M x rk) ∧
    ∀ i, i < x → OutLe ρ (drop1 M x rk) i ∧ SubLe M ρ (drop1 M x rk) i := by
  have hr := rk_take_all I.rank I.r0p I.z2 I.sd I.z1 I.uab x (by omega)
  exact ⟨cons_of_rk hr,hr,D x hx⟩

theorem basic (hs : Principal.standard M) (hg : Good3 M (valuation M)) (hr : Rk M rk) :
    Basic M (valuation M) rk := by
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  exact ⟨I.r0p,I.z2,I.sibDec,I.z1c,I.uat,I.uab,I.r12,I.bumpE2,I.r01,I.e00,
    consistent hs.1 hs.2,hg,hr⟩

theorem context (hs : Principal.standard M) (hg : Good3 M (valuation M)) (hr : Rk M rk)
    (ht : Truncation.Outputs (M.take (M.length-1))) : Context M (valuation M) rk := by
  have I := basic hs hg hr
  constructor
  intro _ x hx
  rw [show M.length-1=x by omega] at ht
  have hR := rk_take_all hr I.r0p I.z2 I.sd I.z1 I.uab x (by omega)
  have hC : Cons (M.take x) (drop1 M x rk) := cons_of_rk hR
  have hs' := Sibling.take (i:=x) hs
  have ha := agree_of_cons hC (consistent hs'.1 hs'.2) hR
  obtain ⟨hG,hle⟩ := Truncation.erase hs hx hg ht
  refine ⟨good3_congr hG (agree_of_cons (consistent hs'.1 hs'.2) hC hR),?_⟩
  intro i hi
  have he := ha i (by rw [lenT hx];exact hi)
  unfold OutLe SubLe
  rw [he.1,he.2]
  exact hle i hi

#print axioms context
end Ytosk.Inverse.Thin
