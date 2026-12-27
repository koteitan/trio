import Inverse.VaultThirdCut

/-! # The subscript at the first copy boundary is independent of all later copies -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Cut
variable (h : Cut N p)
include h

theorem kid (hi : i < p) (hj : j ∈ children N i) : j ≤ p := by
  rw [← h.kids hi] at hj
  have := (mem_children hj).2
  rw [List.length_take] at this;omega

theorem independent (hu : ∀ j, upg N p = some j → j < p)
    (hc : Socket.Partial (N.take (p+1)) p σ)
    (hv : σ.v p = vRhs N σ p) {rk : Bool → Nat → Nat} (hr : Rk N rk)
    (hi : i ≤ p) (m : Nat) (hm : m ≤ rk true p) :
    (rk true i < m → (valuation N).o i = σ.o i) ∧
    (rk false i < m → (valuation N).v i = σ.v i) := by
  induction m generalizing i with
  | zero => constructor <;> intro h; all_goals omega
  | succ m ih =>
    have hl := hi.trans_lt h.size
    have he := consistent h.std.1 h.std.2 i hl
    obtain ⟨hvo,ho,hv'⟩ := hr i hl
    have hi' : m ≤ rk true p := by omega
    constructor
    · intro ht
      have hh : i < p := hi.lt_of_ne (by rintro rfl;omega)
      rw [he.1,(hc _ hh).1,h.same_o hh]
      apply oRhs_congr ((ih hi hi').2 (by omega))
      intro j hj h₁ h₂
      have := ho _ hj h₁ h₂
      exact (ih (h.kid hh hj) hi').1 (by omega)
    intro ht
    have hv₀ : σ.v i = vRhs N σ i := by
      rcases hi.eq_or_lt with rfl|hi'
      · exact hv
      rw [(hc _ hi').2,h.same_v hi']
    rw [he.2,hv₀]
    apply vRhs_congr
    · intro j h₁ hp
      have := (hv' h₁).1 _ hp
      exact (ih ((par_lt _ _ _ _ hp).le.trans hi) hi').2 (by omega)
    · intro j h₁ h₂ hp
      have := (hv' h₁).2.1 h₂ j hp
      have hj : j ≤ p := by
        rcases hi.eq_or_lt with rfl|hi
        · exact (hu _ hp).le
        have := upg_le hp
        omega
      exact (ih hj hi').2 (by omega)
    intro j hj h₁ h₂ hb k hk
    have := (hv' h₁).2.2 h₂ j hj hb k hk
    have hh := hi.lt_of_ne (by rintro rfl;exact h₂ h.zero)
    have hj' := (h.kid hh hj).lt_of_ne (by
      rintro rfl;have hz := h.zero;rw [e2_of_col hb] at hz;contradiction)
    exact (ih (h.kid hj' hk) hi').1 (by omega)

theorem fixed (hu : ∀ j, upg N p = some j → j < p)
    (hc : Socket.Partial (N.take (p+1)) p σ) (hv : σ.v p = vRhs N σ p) :
    (valuation N).v p = σ.v p := by
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  exact (h.independent hu hc hv hr le_rfl _ le_rfl).2 (hr _ h.size).1

#print axioms fixed
end Cut

namespace Cut
variable (h : Cut N p)
include h
theorem back (hj : upg N p = some j) : j < p := by
  obtain ⟨k,hk,_,he,hj'⟩ := upg_spec hj
  rcases hj' with rfl|hh
  · have hh := h.below _ (by omega) (upg_lt h.size hj)
    have hl := anc0_e0_lt (anc0_of_par N 1 k p hk) (par_lt _ _ _ _ hk).ne
    rw [e0_of_col he] at hh
    omega
  exact hh.2
end Cut

namespace Case
variable (h : Case M r L)
include h

theorem parent (hn : 2 ≤ n) : Ytosk.par (expand M n) 1 (r+L) = some r := by
  obtain ⟨d,e,_,_,hd,he⟩ := h.delta
  obtain ⟨q,hq⟩ := h.prev
  rw [h.step hd he,par1_xN h.len h.pos h.anc hq hd hn he,h.one]

theorem upgrade (hn : 2 ≤ n) : upg (expand M n) (r+L) = upg (expand M 2) (r+L) := by
  by_cases hl : L = 1
  · have hh (m : Nat) (hm : 2 ≤ m) : upg (expand M m) (r+L) = none := by
      cases he : upg (expand M m) (r+L) with
      | none => rfl
      | some j =>
        have hi := (h.cut hm).back he
        obtain ⟨k,hk,hj,_⟩ := upg_spec he
        rw [h.parent hm] at hk
        cases hk
        have := par_lt _ _ _ _ hj
        omega
    rw [hh _ hn,hh _ le_rfl]
  have he : r+L+1 < (expand M 2).length := by
    rw [h.length]
    have := h.pos
    omega
  obtain ⟨Q,hq⟩ := expansion_prefix M hn
  have ht : (expand M n).take (expand M 2).length = expand M 2 := by rw [hq,List.take_left]
  rw [← upg_take _ he,ht]

theorem common (hn : 2 ≤ n) :
    (valuation (expand M n)).v (r+L) = (valuation (expand M 2)).v (r+L) ∧
    (valuation (expand M n)).v r = (valuation (expand M 2)).v r := by
  have b := h.cut hn
  have a := h.cut (le_refl 2)
  let σ := valuation (expand M 2)
  have hc : Socket.Partial ((expand M n).take (r+L+1)) (r+L) σ := by
    rw [h.first hn,← h.first (le_refl 2)]
    exact a.partial_read
  have hv : σ.v (r+L) = vRhs (expand M n) σ (r+L) := by
    have hs := h.standard_step 2
    have h₁ := (par1_entry_lt (h.parent hn))
    have h₂ := (par1_entry_lt (h.parent (le_refl 2)))
    unfold σ
    rw [(consistent hs.1 hs.2 _ a.size).2,vRhs,vRhs,if_neg (by omega),if_pos a.zero,
      if_neg (by omega),if_pos b.zero,h.parent hn,h.parent (le_refl 2),h.upgrade hn]
  refine ⟨b.fixed (fun _ => b.back) hc hv,?_⟩
  obtain ⟨rk,hr⟩ := rk_std b.std.1 b.std.2
  have hh := hr _ b.size
  have hp := h.parent hn
  have hv' := (hh.2.2 (by have := par1_entry_lt hp;omega)).1 r hp
  exact (b.independent (fun _ => b.back) hc hv hr (Nat.le_add_right r L) _ le_rfl).2
    (hv'.trans hh.1)

#print axioms common
end Case
end Ytosk.Inverse.ThirdRow
