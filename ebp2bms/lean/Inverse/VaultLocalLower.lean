import Inverse.VaultSweepRefined
import Inverse.VaultLocalBoth
import Ytosk.V3RPReachProof

/-! # Two bounds from the three possible local changes -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Local
open V3Main.SeedPF (rpSucc)


theorem succession : rpSucc x = true ↔ ∃ a b, SuccAt a b x := by
  refine ⟨?_,fun ⟨_,_,h⟩ => V3Main.SeedPF.rpSucc_of_succAt h⟩
  induction x with
  | z => simp [rpSucc]
  | psi a b c ia ib ic =>
    intro h
    cases c with
    | psi c d e =>
      obtain ⟨u,v,hv⟩ := ic (by simpa [rpSucc] using h)
      exact ⟨u,v,.rest hv⟩
    | z =>
      by_cases hb : b = z
      · subst b
        simp only [rpSucc,ne_eq,not_true_eq_false,↓reduceIte] at h
        split at h
        · rename_i ht
          obtain ⟨u,v,hv⟩ := ia h
          exact ⟨u,v,.sub ht.1 ht.2 hv⟩
        contradiction
      cases he : isSucc b with
      | true => exact ⟨a,b,.here hb he⟩
      | false =>
        obtain ⟨u,v,hv⟩ := ib (by simpa [rpSucc,hb,he] using h)
        exact ⟨u,v,.arg hb he hv⟩

theorem ancestor (hs : standard M) (ha : Atomic M) (hi : i < M.length) :
    Anc0 M 0 i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.eq_zero_or_pos i with rfl|hp
    · exact .refl _
    obtain ⟨j,hj⟩ := par0_exists (M := M) (a := i) ⟨0,hp,by
      rw [((sInvX_std' hs.1).resolve_left hs.2).e00];exact ha.2 _ hp hi⟩
    have hl := par_lt _ _ _ _ hj
    exact .step hj (ih _ hl (hl.trans hi))

structure Upper (M : Mat) (r : Nat) (ρ σ : Valn) : Prop where
  counted : ∀ g, par M 0 r = some g → Counted M g r → σ.o g ≤ ρ.o g
  exponent : ∀ g, par M 0 r = some g → col M r = bump M g → σ.v g < ρ.v g
  grand : ∀ g p, par M 0 r = some g → par M 0 g = some p → col M g = bump M p → σ.v p < ρ.v p

section
variable (h : Case M r L)
include h

theorem calls (k : Nat)
    (hn : Good3 (copies M r L (k+2)) (valuation (copies M r L (k+2))))
    (hu : Upper M r (valuation M) (valuation (copies M r L (k+2)))) :
    ∀ i, i < r →
      (DepX M (r+L) true i → LB.RO (natT k) ((valuation M).o i) ((valuation (copies M r L (k+2))).o i)) ∧
      (DepX M (r+L) false i → LB.RS (natT k) ((valuation M).v i) ((valuation (copies M r L (k+2))).v i)) := by
  let σ := valuation (copies M r L (k+2))
  let ρ := valuation M
  have hs := h.standard_step (k+2)
  have hc := consistent h.std.1 h.std.2
  have hd := consistent hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std h.std.1 h.std.2
  have I := h.inv
  have hn' : 2 ≤ k+2 := by omega
  have hv := h.values hn'
  have off : ∀ i, i < r → (¬ DepX M (r+L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r+L) false i → σ.v i = ρ.v i) := by
    intro i hi
    have ht := hv i (h.inside hi)
    exact ⟨fun hh => (ht.1 (fun he => hh he.2)).trans (tau_o_lt hi),
      fun hh => (ht.2 (fun he => hh he.2)).trans (tau_v_lt hi)⟩
  have mid : ∀ j q, j+1 < k+2 → 0 < q → q < L → σ.o (r+(j*L+q)) = ρ.o (r+q) := by
    intro j q hj hq ht
    have hl := Nat.mul_le_mul_right L hj.le
    rw [Nat.succ_mul] at hl
    exact ((hv _ (by rw [h.length];omega : r+(j*L+q) < (copies M r L (k+2)).length)).1
      (fun he => by omega)).trans (tau_o_mid hj ht hq)
  have midV : ∀ q, q < L → σ.v (r+q) = ρ.v (r+q) := by
    intro q hq
    have hl := Nat.mul_le_mul_right L hn'
    exact ((hv _ (by rw [h.length];omega : r+q < (copies M r L (k+2)).length)).2
      (fun he => by omega)).trans (tau_v_x hn' (by omega))
  have root : ∀ j, j+1 < k+2 → σ.o (r+j*L) = omid M r L ρ := by
    intro j hj
    rw [show σ.o _ = _ from h.root hn' (by omega : j < k+2),if_pos hj]
  refine LB.horizontal_bounds h.len h.pos h.par (by omega : 1 ≤ k+2) I.r0p I.z2 I.sibDec I.z1c I.uat
    I.uab I.r12 I.bumpE2 h.zero h.e2 hn' hc h.good hr hd hn rfl off
    (fun q hq hq' => by simpa using mid 0 q (by omega) hq hq') midV root hu.counted ?_ ?_
  · intro g hg hb
    exact LB.t0_base_B h.len h.pos h.par (by omega : 1 ≤ k+2) I.r0p I.z2 I.sibDec I.z1c
      I.uat I.uab I.r12 I.bumpE2 h.zero h.e2 hn' hc h.good hd hn rfl off mid hg hb (hu.exponent g hg hb)
  intro g p hg hp hb
  exact LB.t0_base_P h.len h.pos h.par (by omega : 1 ≤ k+2) I.r0p I.z2 I.sibDec I.z1c
    I.uat I.uab I.r12 I.bumpE2 h.zero h.e2 hn' hc h.good hd hn rfl off root hg hp hb (hu.grand g p hg hp hb)

end

open V3Main.SeedPF in
theorem path (hs : standard M) (ha : Atomic M) (hg : Good3 M (valuation M))
    (hz : col M (M.length-1) ≠ (0,0,0)) :
    (∃ a b, SuccAt a b (evaluate M)) ↔ lastTy M ≠ 1 := by
  have hl := List.length_pos_of_ne_nil ha.1
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  have h0 : col M 0 = (0,0,0) := by
    have h0 := TRIO.stps_head ((std_stts hs.1).resolve_left ha.1)
    cases M <;> exact h0
  have hp := hColReach_holds M hs.1 hs.2 ha.1 hz 0 (ancestor hs ha (by omega)) h0
  have hv := colReach_value I (consistent hs.1 hs.2) hg (by omega : M.length-1+1=M.length) hp
  rw [← Weak.atomic_root ha hs.1 hs.2,rpArg,if_neg (fun he =>
    WfCofH1.hNotSucc M hs.1 hs.2 ha.1 hz _ (evaluate_val hs.1 hs.2) (cof_of_isSucc he))] at hv
  rw [← succession,hv,decide_eq_true_eq]

theorem bounds (h : Case M r L) (ha : Atomic M) (hr : 0 < r) (k : Nat)
    (hn : Good3 (copies M r L (k+2)) (valuation (copies M r L (k+2))))
    (hu : Upper M r (valuation M) (valuation (copies M r L (k+2)))) :
    fs (evaluate M) (natT k) ≤ evaluate (expand M (k+2)) ∧ evaluate (expand M (k+2)) ≤ evaluate M := by
  have I := h.inv
  have hl := h.len
  have hx : M.length-1 = r+L := by omega
  have hz : col M (M.length-1) ≠ (0,0,0) := by
    rw [hx]
    intro he
    have := (par0_spec _).mp h.par
    have := e0_of_col he
    omega
  obtain ⟨a,b,hp⟩ := (path h.std ha h.good hz).mpr (by simp [lastTy,hx,h.zero,h.e2])
  have ht := h.standard_step (k+2)
  have ha' : Atomic (copies M r L (k+2)) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hi' => positive ha h.len (.inl hr.ne') hi hi'⟩
  have hd := dep_anc_x I.uat I.z2 I.r12 I.bumpE2 h.len h.e2 (ancestor h.std ha (by omega))
  have hw := (calls h k hn hu 0 hr).1 hd
  rw [hp.fs_eq_fsD,h.step,Weak.atomic_root ha' ht.1 ht.2,Weak.atomic_root ha h.std.1 h.std.2]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h₁,h₂,_⟩ := hw
  exact ⟨h₁,h₂⟩

#print axioms calls
#print axioms path
#print axioms bounds

end Local
end Ytosk.Inverse.Horizontal
