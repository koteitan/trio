import Inverse.VaultUpgradeLeaf

/-! # Bounds for every row-two direct child with an upgrade -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Upgrade
open T LB ALbE
open V3Main.SeedPF (SVRel)
variable (h : Case M r L)
  (hp : par M 0 (r+L) = some r) (hu : upg M (r+L-1) = some (r+L))
  (I : Thin.Basic M ρ rk) (C : Thin.Context M ρ rk)
include h hp hu I

local notation "V₀" => ρ.v r
local notation "Xo" => t2X1 M r L (drop1 M (r + L) rk)

open Thin.Proved.Ytosk.V3Main.SeedPF
open Thin.Proved.Ytosk.ALbU
variable (hn : ∀ n, Good3 (expand M (n+1)) (valuation (expand M (n+1))))

include C hn in
theorem orbit (n : Nat) :
    (valuation (expand M (n+1))).o r = psi V₀ (shIt V₀ (succ V₀) Xo n) z := by
  have hl := h.len
  obtain ⟨hc,hr,hg,_,_,_,_,_,_,_,_,he⟩ :=
    upg_T_ctx h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hu
  have hs := h.standard_step (n+1)
  have hi : r < (expand M (n+1)).length := by
    rw [h.length];have := Nat.mul_pos (by omega : 0 < n+1) h.pos;omega
  have hcon := consistent hs.1 hs.2
  have hd := (cl_vals hcon (hn n) hi).2
  cases n with
  | zero =>
    rw [show 0+1=1 by rfl,h.one_step] at hi hcon ⊢
    rw [(agree_of_cons hcon hc hr _ hi).1,o_cl_eq hc hg hi]
    unfold t2X1
    rw [he]
    rfl
  | succ n =>
    have hst := t2SVStrict_holds h.std.1 h.std.2 I C hl h.par hp hu
    have hres : SVRel M ρ r L := ⟨sv_rw_ofV3 h.std.1 h.std.2 I C hl h.par hp hu hst⟩
    rw [h.gexp] at hcon hd ⊢
    exact seed_r_value_svV3 h.std.1 h.std.2 I C h.nz h.last_row hl h.par hp hu hres hc hr
      (n+2) (by omega) (fun m hm _ => h.good_all hn m hm) _ hcon hd

include C hn in
theorem bound (k m : Nat) (hkm : k ≤ m+1) :
    RO (natT k) (ρ.o r) ((valuation (expand M (m+1))).o r) := by
  have hot (n : Nat) : isOT (psi V₀ (shIt V₀ (succ V₀) Xo n) z) = true := by
    rw [← orbit h hp hu I C hn n]
    apply (hn n).ot_o
    rw [h.length]
    have := Nat.mul_pos (by omega : 0 < n+1) h.pos
    omega
  rw [orbit h hp hu I C hn m]
  exact upg_virt h.std.1 h.std.2 I C h.nz h.last_row h.len h.par hp hu hot m (leaf h hp hu I k m hkm)

omit I in
include hn in
theorem comparison (hg : Good3 M (valuation M)) (k : Nat) :
    Local.Comparison M r k 0 := by
  obtain ⟨_,hI,hC⟩ := h.setup hg hn
  have hb := bound h hp hu hI hC hn (k+1) (k+2) (by omega)
  unfold Local.Comparison
  rw [Nat.zero_add]
  exact ⟨ro_lb hb,hb.le⟩

#print axioms orbit
#print axioms bound
#print axioms comparison
end Upgrade
end Ytosk.Inverse.ThirdRow
