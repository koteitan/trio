import Inverse.VaultPivot

/-! # Prefix equations in all expansions with at least two copies -/
namespace Ytosk.Inverse.Pivot
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

namespace Case
variable (h : Case M r L d) (hn : 2 ≤ n)
include h

include hn
theorem same : ∀ i, i < r+L → SameAt M (TRIO.gexp M r L d 0 n) i :=
  sameAt_lt h.len h.pos h.anc h.delta hn h.track h.zero
    (hxnb_t1 h.len h.pos h.anc h.delta h.inv.z2 h.inv.z1c h.par n hn)
    (hiu_t1 h.len h.pos h.anc h.delta h.track h.zero h.height hn)
    (hiux_t1 h.len h.pos h.anc h.delta h.track h.zero h.height hn)

theorem before : Socket.Partial M (r+L) (valuation (TRIO.gexp M r L d 0 n)) := by
  intro i hi
  have hs := h.standard_step n
  have hl := len_N (d0:=d) h.len hn
  have hi' : i < (TRIO.gexp M r L d 0 n).length := by
    have := Nat.mul_le_mul_right L hn
    omega
  have hg := consistent hs.1 hs.2 i hi'
  rw [oRhs_same (h.same hn i hi),vRhs_same (h.same hn i hi)] at hg
  exact hg

theorem order : ∃ q m, Rk (TRIO.gexp M r L d 0 n) q ∧
    ∀ i, i < (TRIO.gexp M r L d 0 n).length → ∀ b,
      q b i < m ↔ (i < r+L → ¬ DepX M (r+L) b i) := by
  have hs := h.standard_step (n-1)
  obtain ⟨u,hu⟩ := rk_std h.std.1 h.std.2
  obtain ⟨v,hv⟩ := rk_std hs.1 hs.2
  have I := h.inv
  have ht := rk_N_t1 h.len h.pos h.anc h.delta hn h.track h.zero
    (hxnb_t1 h.len h.pos h.anc h.delta I.z2 I.z1c h.par n hn) h.height
    (hiu_t1 h.len h.pos h.anc h.delta h.track h.zero h.height hn)
    (hiux_t1 h.len h.pos h.anc h.delta h.track h.zero h.height hn)
    (hnd_t1 h.len h.pos h.anc h.delta I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par h.zero n hn) hu hv
  refine ⟨_,rkBound M u + rkBound (TRIO.gexp M r L d 0 (n-1)) v,ht,?_⟩
  intro i hi b
  by_cases he : i < r+L
  · by_cases hd : DepX M (r+L) b i
    · rw [rkN_lt_dep he hd]
      exact iff_of_false (by omega) (fun h' => h' he hd)
    rw [rkN_lt_nodep he hd]
    have hl := h.len
    have := rk_lt_bound M u (show i < M.length by omega) b
    exact iff_of_true (by omega) (fun _ => hd)
  rw [rkN_ge (by omega)]
  have hi' : i-L < (TRIO.gexp M r L d 0 (n-1)).length := by
    rw [len_P (d0:=d) (n:=n) h.len]
    rw [len_N (d0:=d) h.len hn] at hi
    omega
  have := rk_lt_bound _ v hi' b
  exact iff_of_true (by omega) (fun h' => (he h').elim)

#print axioms same
#print axioms order
end Case
end Ytosk.Inverse.Pivot

