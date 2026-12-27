import Inverse.VaultPivotCases
import Ytosk.V3T0V

/-! # Flat repetitions of the final block -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

noncomputable def copies (M : Mat) (r L n : Nat) := TRIO.gexp M r L 0 0 n

def good (M : Mat) (ρ : Valn) : Bool :=
  (List.range M.length).all fun i =>
    isOT (ρ.o i) && isOT (ρ.v i) &&
      decide ((nzs ((children M i).map (cnt M ρ i))).Pairwise (fun a b => b ≤ a))

theorem good_of (h : good M ρ = true) : Good3 M ρ := by
  simp only [good,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i hi => (h i hi).1.1,fun i hi => (h i hi).1.2,fun i hi => (h i hi).2⟩

structure Case (M : Mat) (r L : Nat) : Prop where
  std : standard M
  len : r + L + 1 = M.length
  pos : 0 < L
  par : Ytosk.par M 0 (r+L) = some r
  zero : entry M 1 (r+L) = 0
  good : Good3 M (valuation M)

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem e2 : entry M 2 (r+L) = 0 := h.inv.r12 _ h.zero

theorem step (n : Nat) : expand M n = copies M r L n := by
  have h₁ := h.len
  have h₂ := h.pos
  have hx : M.length-1 = r+L := by omega
  have hh := ((par0_spec _).mp h.par).2.1
  have hs : TRIO.srow M (M.length-1) = 0 := by
    rw [hx,TRIO.srow,← entry_eq,← entry_eq,h.e2,h.zero];rfl
  rw [expand_eq_gexp_t0 M n (by omega) (fun e => by
    have := e.1;rw [hx,← entry_eq] at this;omega) (by rw [hs,hx];exact h.par) hs,hx,
    Nat.add_sub_cancel_left];rfl

theorem standard_step (n : Nat) : standard (copies M r L n) := by
  rw [← h.step]
  exact (trio.step (⟨_,h.std⟩ : trio.State) n).2

theorem length (n : Nat) : (copies M r L n).length = r + n*L :=
  TRIO.gexp_length h.len

include hn
theorem values : ∀ i, i < (copies M r L n).length →
    (¬ (i < r ∧ DepX M (r+L) true i) →
      (valuation (copies M r L n)).o i =
        (tauN r L n (valuation M) (valuation (M.take (r+L))) (omid M r L (valuation M))).o i) ∧
    (¬ (i < r ∧ DepX M (r+L) false i) →
      (valuation (copies M r L n)).v i =
        (tauN r L n (valuation M) (valuation (M.take (r+L))) (omid M r L (valuation M))).v i) := by
  have I := h.inv
  have ht := Sibling.take (i:=r+L) h.std
  have hs := h.standard_step n
  obtain ⟨u,hu⟩ := rk_std ht.1 ht.2
  obtain ⟨v,hv⟩ := rk_std hs.1 hs.2
  have hc := consistent h.std.1 h.std.2
  have hc' := consistent ht.1 ht.2
  exact t0_vals h.len h.pos h.par (by omega : 1 ≤ n) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab
    h.e2 hn (depLike_depX M _) (read_not_dep h.len h.pos h.par I.r0p I.z2 I.sibDec I.z1c I.uat I.uab)
    hc h.good hc' (fun i hi => (chg_off h.len hc h.good hc' hu i hi).2)
    (consistent hs.1 hs.2) hv

#print axioms values
end Case
end Ytosk.Inverse.Horizontal

