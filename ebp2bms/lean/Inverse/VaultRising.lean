import Inverse.VaultRecurrenceLimit

/-! # Bracketing the repeated contribution at an arbitrary starting subscript -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Rising
open Ladder (base offset suffix)
open Horizontal.Short (Band Between)

def index (v : T) := app (base v) wT
def level (v : T) (n : Nat) := offset v + (n+1)
def total (v b : T) := app b (Om (index v))
def stage (v b c : T) (n : Nat) := app b (psi (addN v (n+1)) c z)
def input (v b c : T) : Nat → T
  | 0 => psi (succ v) c z
  | n+1 => psi (succ v) (stage v b c (n+1)) z

structure Data (v b c : T) : Prop where
  ot : isOT v = true
  parts : app (base v) (natT (offset v)) = v
  fixed : sh v (succ v) b = b
  high : ∀ q ∈ summands b, Om (index v) ≤ q
  valid : isOT (psi z b z) = true
  bound : c ≤ b
  fixedC : sh v (succ v) c = c
  otC : isOT (psi z c z) = true
  small : ∀ q ∈ comps z v, q ≤ b

theorem cf (v b : T) : cof (total v b) = .omega := by
  have h₁ : index v ≠ z := fun h => (by have := (app_eq_z h).2;contradiction)
  have h₂ : isSucc (index v) = false := isSucc_app _ (by decide : wT ≠ z)
  have h₃ : cof (index v) = .omega := cof_app _ (by decide : wT ≠ z)
  rw [total,cof_app _ (by simp [Om])]
  simp [Om,cof,h₁,h₂,h₃]

namespace Data
variable (h : Data v b c)
include h

theorem below (n : Nat) : addN v n < index v := by
  rw [index,addN,← suffix h.parts]
  exact app_lt_app_left _ (by
    have hh := Normal.small_node (offset v+n) z
    exact om_lt_om.mp hh |>.trans_le' (Strip.mono.monotone (Nat.le_succ _)))

theorem low (n : Nat) (x : T) : psi (addN v n) x z < Om (index v) :=
  psi_lt_psi_z_iff.mpr (.inl (h.below n))

theorem sequence (a : T) (n : Nat) :
    fs (psi a (total v b) z) (natT (level v n)) = psi a (app b (Om (addN v (n+1)))) z := by
  have h₁ : index v ≠ z := fun h => (by have := (app_eq_z h).2;contradiction)
  have h₂ : isSucc (index v) = false := isSucc_app _ (by decide : wT ≠ z)
  have hf : fs wT (natT (level v n)) = natT (level v n) := (psi.inj (Mountain.fs_W _)).1
  rw [(Normal.omega_psi a (cf v b) _).2,total,fs_app _ (by simp [Om])]
  simp only [Om,fs,h₁,h₂,↓reduceIte]
  rw [index,fs_app _ (by decide : wT ≠ z),hf,level,suffix h.parts];rfl

theorem index_ot (n : Nat) : isOT (addN v n) = true := by
  induction n with
  | zero => simpa [addN,natT] using h.ot
  | succ n ih => rw [addN,Ladder.next];exact isOT_succ ih

theorem base_ot (n : Nat) : isOT (psi (addN v n) c z) = true :=
  isOT_psi_iff.mpr ⟨h.index_ot n,isOT_arg h.otC,rfl,z_le _,
    fun _ hq => comps_lt h.otC _ (comps_mono (z_le _) hq)⟩

theorem small_stage (n : Nat) : ∀ q ∈ comps z (stage v b c n), q ≤ b := by
  intro q hq
  rw [stage,comps_app] at hq
  rcases List.mem_append.mp hq with hh|hh
  · exact (comps_lt h.valid _ hh).le
  rw [comps] at hh
  simp only [List.mem_append,comps,List.not_mem_nil,or_false] at hh
  split at hh
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hh
  rcases hh with rfl|hh|hh
  · exact h.bound
  · exact (comps_lt h.otC _ hh).le.trans h.bound
  rw [addN,comps_app] at hh
  rcases List.mem_append.mp hh with ht|ht
  · exact h.small _ ht
  rw [comps_natT _ _ ht];exact z_le _

theorem stage_ot (ha : isOT a = true) (n : Nat) : isOT (psi a (stage v b c n) z) = true :=
  isOT_psi_iff.mpr ⟨ha,isOT_app_of (isOT_arg h.valid) (h.base_ot _)
    (fun q hq => (h.low _ _).le.trans (h.high _ hq)),rfl,z_le _,
    fun q hq => (h.small_stage n _ (comps_mono (z_le _) hq)).trans_lt (lt_app_of (by simp))⟩

theorem band (ha : isOT a = true) (hv : a ≤ v) (n : Nat) :
    Band (psi a (total v b) z) (psi a (stage v b c n) z) (level v n) := by
  unfold Band
  rw [h.sequence,show level v n + 1 = level v (n+1) by unfold level;omega,h.sequence]
  have hl : app b (Om (addN v (n+1))) ≤ stage v b c n :=
    app_le_app_left b (le_psi_arg (z_le _))
  have ht : stage v b c n < app b (Om (addN v (n+2))) :=
    app_lt_app_left b (psi_lt_psi_z_iff.mpr (.inl (app_lt_app_left _ (Strip.mono (by omega : n+1 < n+2)))))
  refine ⟨h.stage_ot ha n,le_psi_arg hl,seed_frame_lhd (hv.trans_lt (lt_addN (by omega : 1 ≤ n+1)))
    hl ht (.inr ?_) ?_⟩
  · rw [addN,addN,Ladder.next v (n+1),succ]
    exact lhd_prefix (by simp [one])
  intro u _ q hq
  exact .inl ((h.small_stage _ q (comps_mono (z_le _) hq)).trans (le_app_self _ _))
#print axioms band
end Data
end Rising
end Ytosk.Inverse.ThirdRow
