import Inverse.VaultRisingSplit

/-! # Propagating the same moving argument through several collapses -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Rising
open Ladder (base offset suffix)
open Horizontal.Short (Band Between)


theorem high_tail (h : Band c b n) (hb : ∃ d m, b = psi d m z)
    (hc : cof c = .omega) (hn : 1 ≤ n)
    (he : ∀ q ∈ summands (fs c (natT 1)), w ≤ q) :
    ∀ q ∈ summands b, w ≤ q := by
  have hz := Normal.omega_pos hc 0
  have hh : w ≤ fs c (natT 1) := by
    generalize fs c (natT 1) = t at he hz ⊢
    cases t with
    | z => contradiction
    | psi d m t =>
      exact (he (psi d m z) (by simp [summands])).trans (by
        simpa using le_app_self (psi d m z) t)
  obtain ⟨d,m,rfl⟩ := hb
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact hh.trans (((Nested.increasing hc).monotone hn).trans h.low)

def erase (a x s c t : T) :=
  match c with
  | psi d y z =>
    decide (s = d) && decide (t = psi a y z) && decide (cof y = Cof.omega) &&
      decide (a ≤ s) && lt (spArg a z x) (fs y (natT 1)) &&
      decide (∀ q ∈ summands (fs y (natT 1)), Om (succ s) ≤ q) && isOT (app x c)
  | _ => false

theorem erase_ok (he : erase a x s c t = true) (ht : isOT t = true)
    (hn : 1 ≤ n) (h : Wrapped s c b n) :
    Wrapped a t (sf (psi a (sf (add x b)) z)) n := by
  have hw := h.band
  obtain ⟨p,u,y,rfl,rfl,hc,hb,hy⟩ := h
  have hz : u ≠ z := by rintro rfl;contradiction
  simp only [erase,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨_,rfl⟩,hco⟩,ha⟩,hl⟩,hh⟩,ho⟩ := he
  have hg := hw (isOT_app_right ho)
  have hf := (Normal.omega_psi s hco 0).1
  have hv := (Normal.omega_ot ho ((cof_app x (by simp)).trans hf) (n+1)).1
  rw [fs_app _ (by simp)] at hv
  have hx := (hg.before x hv).ot
  rw [fs_app _ hz,summands_app] at hh
  have hm : ∀ q ∈ summands (app p y), ¬ q < Om (succ s) := by
    have hu := high_tail hb hy hc hn (w:=Om (succ s)) (fun q hq => hh q (List.mem_append_right _ hq))
    intro q hq
    rw [summands_app] at hq
    exact ((List.mem_append.mp hq).elim (fun h' => hh q (List.mem_append_left _ h')) (hu q)).not_gt
  have hl' : spArg a z x < app p y := by
    rw [fs_app _ hz] at hl
    exact lt_of_lt_of_le hl (app_le_app_left p (((Nested.increasing hc).monotone hn).trans hb.low))
  have hh' : Om a < psi s (app p y) z :=
    (le_psi_sub ha).trans_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt hl'⟩))
  rw [add_eq_app hx,sf_ot hx,sf_psi_spArg (isOT_sub ht) hx,spArg_app]
  change Wrapped a _ (psi a (step a (spArg a z x) s (app p y) z) z) n
  rw [step,if_pos ⟨hl',hh'⟩,H_of_high (isOT_sub (isOT_app_right ho)) hm]
  exact ⟨_,_,_,rfl,rfl,hc,hb,hy⟩

#print axioms erase_ok
end Rising
end Ytosk.Inverse.ThirdRow
