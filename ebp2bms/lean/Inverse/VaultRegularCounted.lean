import Inverse.VaultRegularMiddle

/-! # The counted indirect case from the sibling inequalities of the source -/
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


open ThirdRow OrderProof
theorem counted (good : Terms) (h : ThirdRow.Case M r L) (hg : Good3 M (valuation M))
    (ht : Twins M (valuation M)) (hp : par M 0 (r+L) = some q) (hne : q ≠ r)
    (hc : Counted M r q) (k : Nat) : AtCentre M r (k+2) := by
  obtain ⟨_,R⟩ := rk_std h.std.1 h.std.2
  have I := Thin.basic h.std hg R
  have C := Thin.context h.std hg R (good _ (Sibling.take h.std)).ot_o
  have hq := (Indirect.rows h hp hne).1
  have hq' : q ∈ CL M r := List.mem_filter.mpr ⟨hq,decide_eq_true hc⟩
  have ha := split_last_max _ _ (cl_sorted M r) hq' (fun _ hd =>
    Gate.last_child h hp hne _ (cl_mem_children hd))
  have hw := Thin.Proved.Ytosk.qnUncRes_of_sibV h.std.1 h.std.2 I h.len h.par hp hne ha
    (upgrade_order h.std hg (consistent h.std.1 h.std.2) ht)
  have hs := Thin.Proved.Ytosk.qn_sigmaB h.std.1 h.std.2 I h.len h.par hp hne ha hw
  suffices hh : ∀ n, 1 ≤ n → Good3 (expand M n) (valuation (expand M n)) from
    middleBound h hp hne ha I C good hs (fun m hm _ => hh m hm)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 1 => exact single good h hg
    | k+2 =>
      exact extend good h hg (ih (k+1) (by omega) (by omega))
        (middleBound h hp hne ha I C good hs (fun m hm hl => ih m hl hm))
    | 0 => omega

#print axioms counted

end Ytosk.Inverse.Regularity

