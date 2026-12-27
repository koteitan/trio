import Inverse.VaultRegularVirtualOrder

/-! # All direct row-two expansions from standardness alone -/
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


open ThirdRow LB ALbE
open Thin.Proved.Ytosk.V3Main.SeedPF
open Thin.Proved.Ytosk.ALbU
variable (h : ThirdRow.Case M r L) (hp : par M 0 (r+L) = some r)
  (hu : upg M (r+L-1) = some (r+L))
  (I : Thin.Basic M (valuation M) rk) (C : Thin.Context M (valuation M) rk)
include h hp hu I C

theorem virtualBound (good : Terms)
    (prev : ∀ m, 1 ≤ m → m < n+2 → Good3 (expand M m) (valuation (expand M m))) :
    AtCentre M r (n+2) := by
  have hd := virtualDec h hp hu I C (prev (n+1) (by omega) (by omega))
  refine ⟨hd,?_⟩
  obtain ⟨hc,hr,_⟩ := upg_T_ctx h.std.1 h.std.2 I C h.nz h.last_row h.len h.par hp hu
  have hst := t2SVStrict_holds h.std.1 h.std.2 I C h.len h.par hp hu
  have hres : SVRel M (valuation M) r L := ⟨sv_rw_ofV3 h.std.1 h.std.2 I C h.len h.par hp hu hst⟩
  have hs := h.standard_step (n+2)
  have hN := consistent hs.1 hs.2
  have hot := (good _ hs).ot_o r (by have := (h.cut (by omega : 2 ≤ n+2)).size;omega)
  rw [Dec,cvals_eq_mapC hN] at hd
  rw [h.gexp] at hd hN hot ⊢
  have he := seed_r_value_svV3 h.std.1 h.std.2 I C h.nz h.last_row h.len h.par hp hu hres hc hr
    (n+2) (by omega) (by
      intro m hm hl τ ht
      rw [← h.gexp] at ht ⊢
      have hs' := h.standard_step m
      obtain ⟨_,R⟩ := rk_std hs'.1 hs'.2
      exact good3_congr (prev m hm hl) (agree_of_cons (consistent hs'.1 hs'.2) ht R))
    _ hN hd
  rw [he] at hot ⊢
  exact (Virtual.atShift h.std.1 h.std.2 I C h.nz h.last_row h.len h.par hp hu (n+1) hot
    (Upgrade.leaf h hp hu I 0 (n+1) (by omega))).le

omit I C hu in
theorem direct (good : Terms) (hg : Good3 M (valuation M)) (k : Nat) :
    AtCentre M r (k+2) := by
  by_cases hu : upg M (r+L-1) = some (r+L)
  · obtain ⟨_,R⟩ := rk_std h.std.1 h.std.2
    have I := Thin.basic h.std hg R
    have C := Thin.context h.std hg R (good _ (Sibling.take h.std)).ot_o
    suffices hh : ∀ n, 1 ≤ n → Good3 (expand M n) (valuation (expand M n)) from
      virtualBound h hp hu I C good (fun m hm _ => hh m hm)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      match n with
      | 1 => exact single good h hg
      | k+2 =>
        exact extend good h hg (ih (k+1) (by omega) (by omega))
          (virtualBound h hp hu I C good (fun m hm hl => ih m hl hm))
      | 0 => omega
  have hx (i) : upg M i ≠ some (r+L) := by
    intro he;rw [ALbU.upg_into_last h.len he] at he;exact hu he
  obtain ⟨gn,hl⟩ := plain good h hg hp hx k
  exact ⟨gn.dec _ (by have := (h.cut (by omega : 2 ≤ k+2)).size;omega),hl.le⟩

#print axioms virtualBound
#print axioms direct

end Ytosk.Inverse.Regularity

