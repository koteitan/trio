import Inverse.VaultRegularFlat

/-! # Side columns need standard terms alone, without ordered siblings -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

open OrderProof Lean
def Terms := ∀ M, standard M → GoodOT M (valuation M)

theorem terms (ho : ∀ M, standard M → Outputs M) : Terms := by
  intro M hs
  obtain ⟨_,R⟩ := rk_std hs.1 hs.2
  exact ⟨ho _ hs,ot_v_of_o (consistent hs.1 hs.2) R (ho _ hs)⟩

structure Prefix (M : Mat) (p : Nat) : Prop where
  std : standard M
  len : p+1 = M.length
  pre : GoodOT (M.take p) (valuation (M.take p))

theorem higher (hC : Cons M ρ) (hG : GoodOT M ρ) (hR : Rk M rk) :
    ∀ n i m, rk false i ≤ n → i < M.length → entry M 1 i ≠ 0 →
      par M 1 i = some m → ρ.v m < ρ.v i :=
  v_par1_lt_ot hC hG.ot_v hG.ot_o hR

def changes : NameMap Name := Id.run do
  let mut m := ({} : NameMap Name)
  for (s,t) in [(``Regular,``Terms),(``Good3,``GoodOT),(``Good3.ot_o,``GoodOT.ot_o),
      (``Good3.ot_v,``GoodOT.ot_v),(``v_par1_lt,``higher),(``Data,``Prefix)] do
    m := m.insert s t
  for f in [`std,`len,`pre,`mk] do
    m := m.insert (``Data ++ f) (``Prefix ++ f)
  return m

set_option maxHeartbeats 3000000 in
run_cmd Lean.Elab.Command.liftCoreM <| Thin.replay [
  ``chg_off, ``v_stable_drop, ``keep, ``vOpt_ot, ``Data.inv, ``Data.agree, ``Data.unchanged,
  ``Extension.Walk.same, ``align, ``ThirdRow.Indirect.earlier_kept, ``Scene.side,
  ``Scene.fixed, ``Scene.zeroOr] changes

#print axioms Thin.Proved.Ytosk.Inverse.OrderProof.Scene.fixed

end Ytosk.Inverse.Regularity

