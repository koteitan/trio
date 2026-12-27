import Inverse.VaultRising

/-! # Normalizing the seed and the enclosing nodes -/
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

namespace Data
variable (h : Data v b c)
include h

omit h in
theorem form (n : Nat) : ∃ y, input v b c n = psi (succ v) y z := by
  cases n <;> simp [input]

theorem input_ot (n : Nat) : isOT (input v b c n) = true := by
  cases n with
  | zero => exact h.base_ot 1
  | succ n => exact h.stage_ot (isOT_succ h.ot) _

theorem update (n : Nat) : shO v (succ v) (psi v (stage v b c n) z) = input v b c (n+1) := by
  rw [shO,shf_self,stage,sh_app,h.fixed,sh_psi_addN h.ot (by omega),h.fixedC,sh_z];rfl

theorem seed (hx : isOT x = true) (hm : ∀ q ∈ summands x, Om (index v) ≤ q)
    (he : spArg v z x = b) (n : Nat) :
    sf (psi v (sf (add x (input v b c n))) z) = psi v (stage v b c n) z := by
  have hu : isOT (app x (input v b c n)) = true :=
    isOT_app_of hx (h.input_ot n) (fun q hq => by
      obtain ⟨y,hy⟩ := form (v:=v) (b:=b) (c:=c) n
      rw [hy];exact (h.low 1 y).le.trans (hm _ hq))
  rw [add_eq_app hu,sf_ot hu,sf_psi_spArg h.ot hu,spArg_app,he]
  cases n with
  | zero =>
    change psi v (step v b (succ v) c z) z = _
    have ho : isOT (app b (psi (succ v) c z)) = true := isOT_arg (h.stage_ot h.ot 0)
    rw [step,if_neg (fun hn => h.bound.not_gt hn.1),add_eq_app ho];rfl
  | succ n =>
    have hh (i : Nat) : shN v i c = c := by
      induction i with
      | zero => rfl
      | succ i ih => rw [shN,ih,h.fixedC]
    have hf (i : Nat) : seqZ v b c i = stage v b c i := by
      rw [seqZ_form h.ot h.fixed h.high h.below,hh];rfl
    have he := hf (n+1)
    rw [seqZ,hf n,stage,sh_app,h.fixed,sh_psi_addN h.ot (by omega),h.fixedC] at he
    exact congrArg (fun y => psi v y z) he

theorem lift (ha : isOT a = true) (hs : isOT s = true) (has : a ≤ s) (hsv : s ≤ v)
    (hx : isOT x = true) (hm : ∀ q ∈ summands x, psi s (total v b) z ≤ q)
    (he : spArg a z x ≤ b) (n : Nat) :
    sf (psi a (sf (add x (psi s (stage v b c n) z))) z) = psi a (stage v b c n) z := by
  have hl : b < stage v b c n := lt_app_of (by simp)
  have hh : Om a < psi s (stage v b c n) z := by
    rcases has.eq_or_lt with rfl|h'
    · exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_le _).trans_lt hl⟩)
    exact psi_lt_psi_z_iff.mpr (.inl h')
  have ht : isOT (app x (psi s (stage v b c n) z)) = true :=
    isOT_app_of hx (h.stage_ot hs n) (fun q hq => (le_psi_arg
      (app_lt_app_left b (h.low (n+1) c)).le).trans (hm _ hq))
  have hu : ∀ q ∈ summands (stage v b c n), ¬ q < psi (succ s) z z := by
    have hlt := hsv.trans_lt (lt_addN (by omega : 1 ≤ n+1))
    intro q hq
    rw [stage,summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact ((le_psi_sub (succ_le_of_lt (hlt.trans (h.below _)))).trans (h.high _ hq)).not_gt
    rw [List.mem_singleton.mp hq]
    exact ((le_psi_sub (succ_le_of_lt hlt)).trans (le_psi_arg (z_le _))).not_gt
  rw [add_eq_app ht,sf_ot ht,sf_psi_spArg ha ht,spArg_app]
  change psi a (step a (spArg a z x) s (stage v b c n) z) z = _
  rw [step,if_pos ⟨he.trans_lt hl,hh⟩,H_of_high hs hu]
#print axioms seed
#print axioms lift
end Data
end Rising
end Ytosk.Inverse.ThirdRow
