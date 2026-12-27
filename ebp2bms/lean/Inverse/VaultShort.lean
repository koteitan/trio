import Inverse.VaultFlatCases

/-! # A shortened last copy between consecutive fundamental sequence terms -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Short

def smaller : T → T → Bool
  | psi a y r, psi b t s =>
    if a = b ∧ y = t then smaller r s
    else if a = b ∧ r = z ∧ s = z then smaller y t
    else lt (psi a y r) (psi b t s) && (comps z (psi a y r)).all (· == z)
  | z, psi _ _ _ => true
  | _, _ => false

theorem smaller_ok (h : smaller x y = true) : Lhd z x y := by
  induction x generalizing y with
  | z =>
    cases y with
    | z => contradiction
    | psi => exact lhd_zero (by simp)
  | psi a u r _ iu ir =>
    cases y with
    | z => contradiction
    | psi b t s =>
      rw [smaller] at h
      split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        exact lhd_app (psi a u z) (ir h)
      split at h
      · rename_i he
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact lhd_psi _ (iu h)
      obtain ⟨hl,hz⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨hl,fun v c _ _ d hd => ⟨z,List.mem_append_right _ (by simp [Gc]),?_⟩⟩
      have he := List.all_eq_true.mp hz d (comps_mono (z_le v) hd)
      exact le_of_eq (eq_of_beq he)

structure Between (l m u : T) : Prop where
  ot : isOT m = true
  low : l ≤ m
  high : Lhd z m u

namespace Between
variable (h : Between x y t)
include h

theorem before (p : T) (ho : isOT (app p t) = true) : Between (app p x) (app p y) (app p t) :=
  ⟨isOT_app_of (isOT_app_left ho) h.ot
    (fun _ hq => (head_le_of_lt h.high.1).trans (summand_ge_of_app ho hq)),
   app_le_app_left p h.low,lhd_app p h.high⟩

theorem collapse (ho : isOT (psi a t z) = true) :
    Between (psi a x z) (psi a y z) (psi a t z) :=
  ⟨ot_of_lhd_frame (isOT_sub ho) ho h.ot h.high,
    by rcases h.low.eq_or_lt with rfl|hl
       · exact le_rfl
       exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)).le,lhd_psi a h.high⟩

end Between

theorem middle (ho : isOT x = true) (hh : Lhd z x y) (n : Nat)
    (ht : isOT (mulT y (n+1)) = true) :
    Between (mulT y n) (app (mulT y n) x) (mulT y (n+1)) := by
  rw [mulT_succ'] at ht ⊢
  have hb : Between z x y := ⟨ho,z_le _,hh⟩
  simpa using hb.before _ ht

def Band (t y : T) (n : Nat) :=
  Between (fs t (natT n)) y (fs t (natT (n+1)))

def passive (a b c t : T) :=
  decide (cof c = Cof.omega) && isOT (app b c) &&
  decide (t = psi a (app (spArg a z b) c) z)

theorem pass (he : passive a b c t = true) (ht : isOT t = true) (h : Band c y n) :
    isOT (app b y) = true ∧ Band t (sf (psi a (app b y) z)) n := by
  simp only [passive,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hc,ho⟩,rfl⟩ := he
  have hn : c ≠ z := by rintro rfl;contradiction
  have hh (v : T) : cof (app v c) = .omega := (cof_app v hn).trans hc
  have hv := (Normal.omega_ot ho (hh b) (n+1)).1
  rw [fs_app _ hn] at hv
  have hv' := (Between.before h b hv).ot
  have hu := Normal.omega_psi a (hh (spArg a z b))
  have hf := (Normal.omega_ot ht (hu n).1 (n+1)).1
  rw [(hu _).2,fs_app _ hn] at hf
  have hs := (Between.before h _ (isOT_arg hf)).collapse hf
  refine ⟨hv',?_⟩
  unfold Band
  rw [(hu _).2,(hu _).2,fs_app _ hn,fs_app _ hn,sf,sf_ot (isOT_sub ht),
    sf_ot hv',sf,add_z_right,sp_eq_spArg,spArg_app,← sp_eq_spArg,sp_fold _ _ hs.ot]
  exact hs

#print axioms pass
#print axioms smaller_ok
#print axioms middle
end Short
end Ytosk.Inverse.Horizontal
