import Inverse.VaultPivotOrder

/-! # All prefix equations independent of the last column survive splicing -/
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

theorem off (hs : Socket.Partial M (r+L) σ) (τ : Valn) (hi : i < r+L) :
    (¬ DepX M (r+L) true i → (glue M (r+L) σ τ z).o i =
      oRhs M (glue M (r+L) σ τ z) i) ∧
    (¬ DepX M (r+L) false i → (glue M (r+L) σ τ z).v i =
      vRhs M (glue M (r+L) σ τ z) i) := by
  have hl := h.len
  have hx (j) (hj : j < M.length) (hn : ¬ DepX M (r+L) true j) : j < r+L := by
    have hne : j ≠ r+L := fun he => hn (he ▸ DepX.leaf)
    omega
  constructor
  · intro hd
    rw [glue_o_lt σ τ z hi hd,(hs i hi).1]
    apply oRhs_congr (glue_v_lt σ τ z hi (fun h' => hd (.ov h'))).symm
    intro j hj hb hu
    have hh : ¬ DepX M (r+L) true j := fun h' => hd (.ochild hj hb hu h')
    exact (glue_o_lt σ τ z (hx j (mem_children hj).2 hh) hh).symm
  intro hd
  rw [glue_v_lt σ τ z hi hd,(hs i hi).2]
  apply vRhs_congr
  · intro j h1 hp
    exact (glue_v_lt σ τ z ((par_lt _ _ _ _ hp).trans hi) (fun h' => hd (.vpar h1 hp h'))).symm
  · intro j h1 h2 hu
    exact (glue_v_lt σ τ z (reads_lt_x hl h.zero hi (.inr ⟨h2,hu⟩))
      (fun h' => hd (.vupg h1 h2 hu h'))).symm
  intro j hj h1 h2 hb k hk
  have hh : ¬ DepX M (r+L) true k := fun h' => hd (.vbump h1 h2 hj hb hk h')
  exact (glue_o_lt σ τ z (hx k (mem_children hk).2 hh) hh).symm

include hn
theorem splice (hs : Socket.Partial M (r+L) σ)
    (ha : ∀ g, g ≤ r → ∀ a, a < (n-1)*L →
      (Ytosk.par (TRIO.gexp M r L d 0 (n-1)) 1 (r+a) = some g ∨
       upg (TRIO.gexp M r L d 0 (n-1)) (r+a) = some g) →
      σ.v g = (valuation (TRIO.gexp M r L d 0 (n-1))).v g) :
    (valuation (TRIO.gexp M r L d 0 n)).o (r+L) =
      (valuation (TRIO.gexp M r L d 0 (n-1))).o r := by
  let N := TRIO.gexp M r L d 0 n
  let P := TRIO.gexp M r L d 0 (n-1)
  let τ := shiftV (valuation P) L
  let γ := glue M (r+L) σ τ z
  obtain ⟨q,m,hq,hm⟩ := h.order hn
  have I := h.inv
  have hsP := h.standard_step (n-1)
  have hsN := h.standard_step n
  have hc := cons_copy (ρ:=σ) (Z:=fun _ => z) h.len h.pos h.anc h.delta hn
    h.track h.height (consistent hsP.1 hsP.2) (by
      intro g hg a ha' he
      have hd := hnd_t1 h.len h.pos h.anc h.delta I.r0p I.z2 I.sibDec I.z1c
        I.uat I.uab h.par h.zero n hn g hg a ha' he
      rw [glueZ_v_lt _ _ _ (by have := h.pos;omega) hd]
      exact ha g hg a ha' he)
  have hl := len_N (d0:=d) h.len hn
  have ht : Until N q m γ := by
    intro i hi
    by_cases he : i < r+L
    · have hh := h.off hs τ he
      unfold N γ
      rw [oRhs_same (h.same hn i he),vRhs_same (h.same hn i he)]
      exact ⟨fun h' => hh.1 ((hm i hi _).mp h' he),fun h' => hh.2 ((hm i hi _).mp h' he)⟩
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp he)
    have hh := hc a (by unfold N at hi;omega)
    exact ⟨fun _ => hh.1,fun _ => hh.2⟩
  have hp : r+L < N.length := by
    have := Nat.mul_pos (by omega : 0 < n-1) h.pos
    unfold N;omega
  rw [(agree (consistent hsN.1 hsN.2) hq ht hp).1 ((hm _ hp _).mpr (fun h' => (lt_irrefl _ h').elim))]
  unfold γ
  rw [glue_o_ge _ _ _ le_rfl]
  simp [τ,shiftV,P]

#print axioms splice
end Case
end Ytosk.Inverse.Pivot

