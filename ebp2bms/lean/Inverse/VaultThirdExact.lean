import Inverse.VaultThirdMoving

/-! # Exact equality when the final omega is inside the previous argument -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Moving
open Normal (omega_psi omega_ot)

def out (b : T) (n : Nat) := psi z (fs b (natT (n+2))) z
def input (b : T) (n : Nat) := psi one (fs b (natT (n+2))) z

namespace Path
variable (h : Path b) (ho : isOT (psi z b z) = true)
include h

theorem update (n : Nat) : shO z one (out b n) = input b (n+1) := by
  rw [out,input,shO,shf_self,h.next (n+1),sh_z]

include ho

theorem output (n : Nat) : isOT (out b n) = true := by
  have he := omega_psi z h.cofinal (n+2)
  rw [out,← he.2]
  exact (omega_ot ho he.1 _).1

theorem step (hx : isOT x = true) (hm : ∀ q ∈ summands x, Lift.W ≤ q)
    (he : spArg z z x < fs b (natT 2)) (n : Nat) :
    sf (psi z (sf (add x (input b n))) z) = out b n := by
  let y := fs b (natT (n+2))
  have hv : isOT (psi z y z) = true := h.output ho n
  have hu : isOT (psi one y z) = true :=
    isOT_psi_iff.mpr ⟨isOT_one,isOT_arg hv,rfl,z_le _,fun q hq =>
      comps_lt hv q (comps_mono (z_le _) hq)⟩
  have ht : isOT (app x (psi one y z)) = true :=
    isOT_app_of hx hu (fun q hq => (Normal.small_node 0 y).le.trans (hm _ hq))
  have hl : spArg z z x < y := he.trans_le ((Nested.increasing h.cofinal).monotone (by omega : 2 ≤ n+2))
  have hc : cut (add one one) y = y := cut_all_ge (fun q hq => (h.stays n q hq).not_gt)
  have hp : psi z z z < psi one y z := psi_lt_psi_z_iff.mpr (.inl (by decide))
  change sf (psi z (sf (add x (psi one y z))) z) = psi z y z
  rw [add_eq_app ht,sf_ot ht,sf_psi_spArg isOT_z ht,spArg_app,← sp_eq_spArg,
    sp,if_pos ⟨hl,hp⟩]
  simp only [hc,sub]
  rw [if_neg (show ¬ lt (psi one y z) (psi one y z) = true from lt_irrefl' _),add_z_right]
  rfl
end Path

def accepts (M : Mat) (L : Nat) (b : T) :=
  Direct.check M L && path b && isOT (psi z b z) &&
    decide (High.arg M L < fs b (natT 2)) &&
    decide ((valuation (expand M 2)).o (0+L) = input b 0) &&
    decide (evaluate M = psi z b z)

def found (M : Mat) :=
  match evaluate M with
  | z => false
  | psi _ b _ => accepts M (M.length-1) b

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M L b = true) :
    Remaining.At M ∧ ∀ n, Good (expand M (n+2)) ∧
      evaluate (expand M (n+2)) = fs (evaluate M) (natT (n+2)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hb⟩,ho⟩,hm⟩,hu⟩,hv⟩ := h
  have hp := path_of hb
  have hd := Direct.base_of hs hc
  have ht (i) : transport M 0 (0+L) (out b i) = input b (i+1) := by
    simp only [transport,hd.v₀,hd.v₁,hp.update]
  have he (n : Nat) : Good (expand M (n+2)) ∧
      evaluate (expand M (n+2)) = fs (evaluate M) (natT (n+2)) := by
    have hh := hd.loop hd.good hu ht (hp.step ho hd.ot hd.high hm)
      (hp.output ho) (fun i q hq => (Normal.small_node 0 _).le.trans (hd.bound _ hq)) n
    have hl := hd.standard_step (n+2)
    rw [Weak.atomic_root (hd.atomic ha (by omega)) hl.1 hl.2,hv,(omega_psi z hp.cofinal _).2]
    exact ⟨hh.1,hh.2.2⟩
  have hw : cof (evaluate M) = .omega := by rw [hv];exact (omega_psi z hp.cofinal 0).1
  have hx : isOT (evaluate M) = true := by rw [hv];exact ho
  refine ⟨⟨hx,fun i => ⟨i+2,le_rfl,?_⟩⟩,he⟩
  rw [(he i).2]
  exact ⟨(Nested.increasing hw (by omega : i < i+2)).le,(omega_ot hx hw _).2⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  split at h
  · contradiction
  exact (sound hs ha h).1

#print axioms Path.step
#print axioms sound
#print axioms found_sound
end Moving
end Ytosk.Inverse.ThirdRow
