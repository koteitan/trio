import Inverse.VaultLocalTest

/-! # A free final value cannot change the subscript of its row-one parent -/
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


theorem unaffected (hs : Socket.Partial M (r+L) σ) (hi : i < r+L) :
    (¬ DepX M (r+L) true i → (valuation M).o i = σ.o i) ∧
    (¬ DepX M (r+L) false i → (valuation M).v i = σ.v i) := by
  have hl := h.len
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  let E := fun b j => r+L ≤ j ∨ DepX M (r+L) b j
  have le {c} (hc : c < M.length) (hd : ¬ DepX M (r+L) true c) : ¬ E true c := by
    rintro (hh|hh)
    · exact hd (by rw [show c = r+L by omega];exact .leaf)
    exact hd hh
  have key : (¬ E true i → (valuation M).o i = σ.o i) ∧
      (¬ E false i → (valuation M).v i = σ.v i) := by
    refine cons_agree E (consistent h.std.1 h.std.2) hr
      (fun j _ hj => (hs j (lt_of_not_ge (fun hv => hj (.inl hv)))).1)
      (fun j _ hj => (hs j (lt_of_not_ge (fun hv => hj (.inl hv)))).2) ?_ ?_ i (by omega)
    · intro j _ hj
      exact ⟨fun hh => hj (hh.imp_right DepX.ov),fun c hc hb => le (mem_children hc).2
        (fun hh => hj (.inr (.ochild hc hb.1 hb.2 hh)))⟩
    intro j _ hj he
    have ht : j < r+L := lt_of_not_ge fun hv => hj (.inl hv)
    refine ⟨fun c hc hh => ?_,fun hz c hc hh => ?_,fun hz c hc hb k hk => le (mem_children hk).2
      (fun hh => hj (.inr (.vbump he hz hc hb hk hh)))⟩
    · exact hh.elim (fun hv => (not_le_of_gt ((par_lt _ _ _ _ hc).trans ht)) hv)
        (fun hv => hj (.inr (.vpar he hc hv)))
    exact hh.elim (fun hv => (not_le_of_gt (reads_lt_x hl h.zero ht (.inr ⟨hz,hc⟩))) hv)
      (fun hv => hj (.inr (.vupg he hz hc hv)))
  exact ⟨fun hd => key.1 (not_or.mpr ⟨hi.not_ge,hd⟩),fun hd => key.2 (not_or.mpr ⟨hi.not_ge,hd⟩)⟩

theorem frozen (hs : Socket.Partial M (r+L) σ) : σ.v r = (valuation M).v r := by
  have I := h.inv
  exact ((unaffected h hs (par_lt _ _ _ _ h.par)).2
    (not_depX_v_r1 h.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par h.zero)).symm

theorem unchanged (hs : Socket.Partial M (r+L) σ) :
    glueQ M (r+L) (valuation M) σ σ.o σ.v = σ := by
  have ho (j) : (glueQ M (r+L) (valuation M) σ σ.o σ.v).o j = σ.o j := by
    rcases lt_or_ge j (r+L) with hj|hj
    · by_cases hd : DepX M (r+L) true j
      · exact glueQ_o_dep hj hd
      rw [glueQ_o_lt hj hd,(unaffected h hs hj).1 hd]
    exact glueQ_o_ge hj
  have hv (j) : (glueQ M (r+L) (valuation M) σ σ.o σ.v).v j = σ.v j := by
    rcases lt_or_ge j (r+L) with hj|hj
    · by_cases hd : DepX M (r+L) false j
      · exact glueQ_v_dep hj hd
      rw [glueQ_v_lt hj hd,(unaffected h hs hj).2 hd]
    exact glueQ_v_ge hj
  exact congrArg₂ Valn.mk (funext ho) (funext hv)

theorem feed (m : Nat) :
    (valuation (expand M (m+3))).o (r+L) = (valuation (expand M (m+2))).o r := by
  rw [h.step,h.step]
  exact h.splice (by omega : 2 ≤ m+3) (h.before (by omega)) (fun _ _ _ _ _ => rfl)

theorem partial_step (hn : 2 ≤ n) :
    Socket.Partial M (r+L) (valuation (expand M n)) := by
  rw [h.step]
  exact h.before hn

theorem seed_form (hg : Good3 M (valuation M)) (m : Nat) :
    ∃ y, (valuation (expand M (m+3))).o (r+L) = psi ((valuation M).v r) y z := by
  have hs := (trio.step (⟨_,h.std⟩ : trio.State) (m+2)).2
  have ht : r < (expand M (m+2)).length := by
    rw [h.step,len_N h.len (by omega)]
    have := h.pos
    omega
  have hc : Cons (expand M (m+2)) (valuation (expand M (m+2))) := consistent hs.1 hs.2
  obtain ⟨y,hy⟩ := o_psi_sub hc ht
  rw [frozen h (partial_step h (by omega)),sf_ot (hg.ot_v _ (by have := h.len;omega))] at hy
  exact ⟨y,(feed h m).trans hy⟩

#print axioms frozen
#print axioms seed_form
end Local
end Ytosk.Inverse.Pivot
