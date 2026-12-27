import Inverse.VaultLocalCap

/-! # Only the seed needs a comparison when the two parents coincide -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Local
open WfQrL1 (glueQ glueQ_o_ge glueQ_v_ge glueQ_o_dep glueQ_v_dep glueQ_o_lt glueQ_v_lt)
variable {a b w μ : T}
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

variable {s k : Nat}

def initial (M : Mat) (r L s : Nat) :=
  decide (par M 0 (r+L) = some r → (valuation (expand M (s+2))).o r ≤ (valuation M).o r)

def valid (M : Mat) (p m : Nat) :=
  let σ := valuation (expand M (m+3))
  (List.range (p+1)).all fun i => isOT (σ.o i) && isOT (σ.v i)

theorem valid_iff :
    valid M (r+L) m = true ↔
    ∀ i, i ≤ r+L → Single ((valuation (expand M (m+3))).o i) ∧
      isOT ((valuation (expand M (m+3))).v i) = true := by
  simp only [valid,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true]
  constructor
  · intro ht i hi
    have hs : standard (expand M (m+3)) := by rw [h.step];exact h.standard_step _
    have hn : i < (expand M (m+3)).length := by
      rw [h.step,len_N h.len (by omega)]
      have := Nat.mul_pos (by omega : 0 < m+3-1) h.pos
      omega
    exact ⟨⟨(ht i hi).1,o_psi_form (consistent hs.1 hs.2) hn⟩,(ht i hi).2⟩
  exact fun ht i hi => ⟨(ht i hi).1.1,(ht i hi).2⟩

theorem check (hg : Good3 M (valuation M)) (hi : initial M r L s = true)
    (hv : ∀ t, t ≤ k → valid M (r+L) (s+t) = true) :
    Check M r L (s+k) := by
  induction k with
  | zero =>
    have hh := (valid_iff h).mp (hv 0 le_rfl)
    refine ⟨hh,fun hp => direct h hg hp (partial_step h (by omega)) (hh _ le_rfl).1.1
      (seed_form h hg _) ?_⟩
    rw [feed h]
    exact of_decide_eq_true hi hp
  | succ k ih =>
    have hh := (valid_iff h).mp (hv _ le_rfl)
    refine ⟨hh,fun hp => direct h hg hp (partial_step h (by omega)) (hh _ le_rfl).1.1
      (seed_form h hg _) ?_⟩
    rw [feed h,show s+k.succ+2 = s+k+3 by omega]
    exact (ih (fun t ht => hv t (by omega))).2 hp

def test (M : Mat) (r L s k : Nat) :=
  Horizontal.good M (valuation M) && initial M r L s &&
    (List.range (k+1)).all fun t => valid M (r+L) (s+t)

theorem accepted (ha : Atomic M) (ht : test M r L s k = true) : Vault.Sweep.Band M k (s+k+3) := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ht
  obtain ⟨⟨hg,hi⟩,hv⟩ := ht
  exact band h (Horizontal.good_of hg) ha s k fun t ht =>
    check h (Horizontal.good_of hg) hi (fun i hl => hv _ (by omega))

omit h in
theorem fails (ob : Vault.Sweep.Obstruction D) (hc : Case D.1 r L d) :
    ∃ k, ∀ n, k ≤ n → ∀ s, test D.1 r L s n = false := by
  obtain ⟨k,hk⟩ := Vault.Sweep.obstruction_misses ob
  exact ⟨k,fun n hn _ => Bool.eq_false_iff.mpr (fun ht => hk n hn _ (accepted hc ob.large.atomic ht))⟩

omit h in
theorem counterexample (ob : Vault.Sweep.Obstruction D) (hc : Case D.1 r L d)
    (hg : Good3 D.1 (valuation D.1)) (hi : initial D.1 r L s = true) :
    ∃ m, s ≤ m ∧ valid D.1 (r+L) m = false := by
  obtain ⟨k,hk⟩ := Vault.Sweep.obstruction_misses ob
  by_contra! hn
  exact hk k le_rfl _ (band hc hg ob.large.atomic s k fun _ _ =>
    check hc hg hi (fun i _ => Bool.eq_true_of_not_eq_false (hn _ (by omega))))

#print axioms accepted
#print axioms fails
#print axioms counterexample
end Local
end Ytosk.Inverse.Pivot
