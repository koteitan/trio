import Inverse.VaultRegularStrict

/-! # No child-order assumption on any row-zero expansion -/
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

open Horizontal (copies)
open Localized.Ytosk.Inverse.Horizontal.Local (upper calls)

theorem flat (H : Horizontal.Case M r L) (ht : Outputs (M.take (r+L))) (k : Nat)
    (ho : Outputs (expand M (k+3))) :
    Good3 (expand M (k+3)) (valuation (expand M (k+3))) := by
  rw [H.step] at ho ⊢
  let n := k+3
  let N := copies M r L n
  have hn : 2 ≤ n := by unfold n;omega
  have I := H.inv
  have hs := H.standard_step n
  have hs' := Sibling.take (i:=r+L) H.std
  obtain ⟨_,R⟩ := rk_std hs.1 hs.2
  have C := consistent H.std.1 H.std.2
  have D := consistent hs.1 hs.2
  have hot : GoodOT N (valuation N) := ⟨ho,ot_v_of_o D R ho⟩
  have off (i) (hi : i < r) (hd : ¬ DepX M (r+L) true i) :
      (valuation N).o i = (valuation M).o i :=
    ((H.values hn _ (H.inside hi)).1 (fun he => hd he.2)).trans (tau_o_lt hi)
  have mid (j) (hj : j+1 < n) : (valuation N).o (r+j*L) = omid M r L (valuation M) := by
    unfold N;rw [H.root hn (by omega : j < n),if_pos hj]
  have ha : (valuation N).o (r+(n-1)*L) = (valuation (M.take (r+L))).o r := by
    unfold N;rw [H.root hn (by omega : n-1 < n),if_neg (by omega)]
  have last (g) (hp : par M 0 r = some g) (hc : Counted M g r) : Counted N g (r+(n-1)*L) :=
    LB.counted_root0 H.len H.pos H.par H.zero I.r0p I.z2 I.sibDec I.z1c I.uab I.r12 hn hp hc
      (by omega) (by omega)
  have hb : Bridge M r N (valuation N) :=
    ⟨hot,fun g hp hc => dec_g0 H.len H.pos H.par (by omega) I.r0p I.z2 I.sibDec I.z1c
      I.uat I.uab H.zero H.e2 hn C H.good D hot hp hc off mid ha (last _ hp hc) (cutRow H ht)⟩
  have hu := upper H k hb (Truncation.drop H.std H.len H.good ht r)
  have hh := calls H (k+1) hb hu
  exact good3_N_t0 H.len H.pos H.par (by omega) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab
    H.zero H.e2 hn C H.good D hot (consistent hs'.1 hs'.2)
    (Truncation.erase H.std H.len H.good ht).1
    (fun i hi hl => (H.values hn i hl).1 (fun he => hi.not_gt he.1)) off
    (fun i hi hd => ((hh i hi).1 hd).le) mid ha last (fun _ _ _ => cutRow H ht)

#print axioms flat

end Ytosk.Inverse.Regularity

