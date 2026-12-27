import Inverse.VaultLocalPivot

/-! # Two-sided bounds for every column depending on a row-one leaf -/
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


theorem engine (hg : Good3 M (valuation M)) (hs : Socket.Partial M (r+L) σ)
    (ht : ∀ i, i ≤ r+L → Single (σ.o i) ∧ isOT (σ.v i) = true)
    (hy : ∃ y, σ.o (r+L) = psi ((valuation M).v r) y z)
    (hu : Ytosk.par M 0 (r+L) = some r → σ.o r ≤ (valuation M).o r) :
    ∀ i, i < r+L →
      (DepX M (r+L) true i → LB.RO (σ.o (r+L)) ((valuation M).o i) (σ.o i)) ∧
      (DepX M (r+L) false i → LB.RS (σ.o (r+L)) ((valuation M).v i) (σ.v i)) := by
  have I := h.inv
  have hl := h.len
  have hp := h.pos
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  have hc := consistent h.std.1 h.std.2
  have hq' : ∃ q, Ytosk.par M 0 (r+L) = some q ∧ Anc0 M r q := by
    have hx := h.anc
    generalize he : r+L = j at hx ⊢
    cases hx with
    | refl => omega
    | step ha hb => exact ⟨_,ha,hb⟩
  obtain ⟨q,hq,hrq⟩ := hq'
  have ho := o_last_t1 hl hc hg h.par (by have := par1_entry_lt h.par;omega) h.zero
  obtain ⟨y,hy⟩ := hy
  have hx : LB.RO (σ.o (r+L)) ((valuation M).o (r+L)) (σ.o (r+L)) := by
    refine ⟨_,_,_,_,ho,hy,hg.ot_o _ (by omega),(ht _ le_rfl).1.1,rfl,?_,?_,?_,.inl ?_⟩
    · rw [ho];exact fun he => succ_ne_z _ (psi.inj he).1
    · rw [ho,WfQrL11.fsD_om_succ]
    · rw [ho,hy];exact (psi_lt_psi_z_iff.mpr (.inl (lt_succ_self _))).le
    rw [hy];simp
  have H := LB.lb_engine (ρN:=σ) hc hg hl hr rfl
    (fun i hi _ => by rw [unchanged h hs];exact (hs i hi).1.symm)
    (fun i hi _ => by rw [unchanged h hs];exact (hs i hi).2.symm) hx
    (fun i hi hd => LB.oShapeD_of_oShape hi hd
      (hOS_t1 hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.zero hq i hi hd))
    (fun _ hi hd => dv_shape hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.zero hq hi hd)
    (fun i hi _ => (ht i hi).1) (fun i hi _ => (ht i hi.le).2)
    (by
      intro i K R hi hd hv hk
      have he := (mem_children_iff.mp (show r+L ∈ children M i by simp [hk])).2
      have hqi : q = i := Option.some.inj (hq.symm.trans he)
      subst q
      rcases hrq.le.eq_or_lt with hri|hri
      · subst i;exact .inl (hu he)
      right
      intro u v huv htr
      have hs' : (valuation M).v r < (valuation M).v i := hF1_t1 hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h.par hc hg hr i hri hi hd hv
      have hh : psi ((valuation M).v i) z z < psi u v z := htr.2
      rw [← huv,hy,psi_lt_psi_z_iff] at hh
      exact hh.elim hs'.not_gt (fun he => hs'.ne he.1.symm))
  exact fun i hi =>
    ⟨fun hd => (H _ true i (Nat.lt_succ_self _) (.inl hi) hd).1,
     fun hd => H _ false i (Nat.lt_succ_self _) (.inl hi) hd⟩

def Check (M : Mat) (r L m : Nat) : Prop :=
  let σ := valuation (expand M (m+3))
  (∀ i, i ≤ r+L → Single (σ.o i) ∧ isOT (σ.v i) = true) ∧
  (par M 0 (r+L) = some r → σ.o r ≤ (valuation M).o r)

theorem bounds (hg : Good3 M (valuation M)) (hm : Check M r L m)
    (ha : Anc0 M i (r+L)) (hi : i < r+L) :
    fsD ((valuation M).o i) ((valuation (expand M (m+2))).o r) ≤
      (valuation (expand M (m+3))).o i ∧ (valuation (expand M (m+3))).o i ≤ (valuation M).o i := by
  have I := h.inv
  have hd := dep_anc_x I.uat I.z2 I.r12 I.bumpE2 h.len h.zero ha
  have he := (engine h hg (partial_step h (by omega : 2 ≤ m+3)) hm.1 (seed_form h hg m) hm.2 i hi).1 hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h₁,h₂,_⟩ := he
  rw [← feed h m]
  exact ⟨h₁,h₂⟩

#print axioms engine
#print axioms bounds
end Local
end Ytosk.Inverse.Pivot
