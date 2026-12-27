import Inverse.VaultFlat

/-! # Copy roots, constant subscripts and unchanged side subtrees -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (safe quiet spine)

def fixed (M : Mat) (π : Nat → Bool) :=
  (List.range M.length).all fun i =>
    safe M π i && (π i || quiet π (children M i))

theorem support {p : Nat} {b : Bool} (ht : fixed M π = true) (hp : π p = true)
    (h : DepX M p b i) (hi : i < M.length) : b = true ∧ π i = true := by
  induction h with
  | leaf => exact ⟨rfl,hp⟩
  | ochild hc _ _ _ ih =>
    have h := (ih (mem_children hc).2).2
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr hi))).2
    refine ⟨rfl,(Bool.or_eq_true_iff.mp hh).resolve_right (fun hq => ?_)⟩
    have hx := List.all_eq_true.mp hq _ hc
    simp [h] at hx
  | ov _ ih => exact (Bool.false_ne_true (ih hi).1).elim
  | vpar _ he _ ih => exact (Bool.false_ne_true (ih ((par_lt _ _ _ _ he).trans hi)).1).elim
  | vupg _ _ he _ ih => exact (Bool.false_ne_true (ih (upg_lt hi he)).1).elim
  | vbump _ _ hj hb hk _ ih =>
    have h := (ih (mem_children hk).2).2
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ht _ (List.mem_range.mpr hi))).1
    have hx := List.all_eq_true.mp hh _ hj
    simp only [hb,ne_eq,not_true_eq_false,decide_false,Bool.false_or] at hx
    have hz := List.all_eq_true.mp hx _ hk
    simp [h] at hz

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

include hn
omit hn in
theorem inside (hi : i < r) : i < (copies M r L n).length := by rw [h.length];omega

theorem root (hk : k < n) :
    (valuation (copies M r L n)).o (r+k*L) =
      if k+1 < n then omid M r L (valuation M) else (valuation (M.take (r+L))).o r := by
  have hl : r+k*L < (copies M r L n).length := by
    rw [h.length];exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hk h.pos) _
  rw [(h.values hn _ hl).1 (by rintro ⟨hh,_⟩;omega)]
  split
  · exact tau_o_root (by assumption) h.pos
  · have he : k = n - 1 := by omega
    subst k
    simpa only [Nat.add_zero] using (tau_o_last (r:=r) (n:=n) (ρ:=valuation M)
      (ρ':=valuation (M.take (r+L))) (oMid:=omid M r L (valuation M)) h.pos)

variable (ht : fixed M π = true) (hp : π (r+L) = true)
include ht hp
theorem subscript (hi : i < r) :
    (valuation (copies M r L n)).v i = (valuation M).v i := by
  have hl := h.len
  rw [(h.values hn _ (h.inside hi)).2 (fun h' =>
    Bool.false_ne_true (support ht hp h'.2 (by omega)).1)]
  exact tau_v_lt hi

theorem branch (hi : i < r) (hq : π i = false) :
    (valuation (copies M r L n)).o i = (valuation M).o i := by
  have hl := h.len
  rw [(h.values hn _ (h.inside hi)).1 (fun h' =>
    Bool.false_ne_true (hq.symm.trans (support ht hp h'.2 (by omega)).2))]
  exact tau_o_lt hi

#print axioms root
#print axioms branch
end Case
end Ytosk.Inverse.Horizontal

