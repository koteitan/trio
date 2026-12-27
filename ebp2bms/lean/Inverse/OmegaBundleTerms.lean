import Inverse.OmegaBundles

/-! # Towers ending in an arbitrary finite multiple of Lift.W -/
namespace Ytosk.Inverse.Index.OmegaTower.Bundle
open T Forest Levels
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
open Mountain (upper upper_ge)
open Term (exbOT)

variable {n k i j r p q t m l : Nat} {M : Mat} {ρ : Valn} {x y : T}


def pile (k : Nat) := mulT Lift.W k
def core (k m : Nat) := tower wT (pile k) m
def capArg (k m r : Nat) := app (core k m) (Om (natT r))
def cappedValue (n k i r : Nat) := psi z (tower wT (capArg k (n-i) r) (i+1)) z
def tagValue (n k : Nat) := psi z (core k (n+1)) z

structure Ready (x : T) : Prop where
  ot : isOT (psi z (upper x) z) = true
  lt : x < upper x

theorem Ready.valid (h : Ready x) : isOT x = true := isOT_arg (isOT_arg h.ot)

theorem Ready.up (h : Ready x) : Ready (upper x) := by
  by_cases he : x = z
  · subst x;exact ⟨by decide,by decide⟩
  have hg : Gap wT x := ⟨h.ot,lt_of_le_of_ne (z_le _) (Ne.symm he)⟩
  exact ⟨(hg.iterate h.lt 1).ot,psi_lt_psi.mpr (.inr (.inl ⟨rfl,h.lt⟩))⟩

theorem Ready.tower (h : Ready x) (m : Nat) : Ready (Index.tower wT x m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.up

theorem Ready.withSmall (h : Ready x) (hr : r ≤ 1)
    (hh : ∀ q ∈ summands x, Lift.W ≤ q)
    (hl : app x (Om (natT r)) < upper (app x (Om (natT r)))) :
    Ready (app x (Om (natT r))) := by
  have hu := isOT_arg h.ot
  have hs : isOT (Om (natT r)) = true := Markers.tw_ot (isOT_natT _) 1
  have ht := isOT_app_of h.valid hs (fun q hq => (small hr).le.trans (hh q hq))
  have hx : x < app x (Om (natT r)) := lt_app_of (by simp [Om])
  have he : upper x < upper (app x (Om (natT r))) :=
    psi_lt_psi.mpr (.inr (.inl ⟨rfl,hx⟩))
  have hw : isOT (upper (app x (Om (natT r)))) = true :=
    isOT_psi_iff.mpr ⟨by decide,ht,rfl,z_le _,by
      intro t ht'
      rw [comps_app,comps_nil_of_lt_Om hs (small hr),List.append_nil] at ht'
      exact (comps_lt hu _ ht').trans hx⟩
  refine ⟨isOT_psi_iff.mpr ⟨rfl,hw,rfl,z_le _,?_⟩,hl⟩
  intro t ht'
  rw [Mountain.upper,comps,if_neg (by simp [lt_z_false]),comps,List.append_nil,comps_app] at ht'
  rcases List.mem_cons.mp ht' with rfl|ht'
  · exact hl
  have hh' : ∀ t ∈ comps z (Om (natT r)), t < Lift.W := by interval_cases r <;> decide
  rw [List.append_assoc] at ht'
  rcases List.mem_append.mp ht' with ht'|ht'
  · apply lt_trans _ he;apply comps_lt h.ot
    rw [Mountain.upper,comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ ht')
  rcases List.mem_append.mp ht' with ht'|ht'
  · exact (hh' t ht').trans_le (upper_ge _)
  apply lt_trans _ he;apply comps_lt h.ot
  rw [Mountain.upper,comps,if_neg (by simp [lt_z_false]),comps,List.append_nil]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ ht')

theorem pile_ot (k : Nat) : isOT (pile k) = true := isOT_mulT (by decide : isOT Lift.W = true) ⟨_,_,rfl⟩ k
theorem pile_inc : StrictMono pile := strictMono_nat_of_lt_succ (mulT_lt_succ ⟨_,_,rfl⟩)

theorem pile_ready (k : Nat) : Ready (pile k) := by
  have hl : pile k < upper (pile k) := by
    cases k with
    | zero => decide
    | succ k => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
  have hu : isOT (upper (pile k)) = true := by
    refine isOT_psi_iff.mpr ⟨by decide,pile_ot _,rfl,z_le _,?_⟩
    intro t ht
    have h : ∀ t ∈ comps wT Lift.W, t = z := by decide
    rw [h t (comps_mulT k _ ht)]
    cases k with
    | zero => contradiction
    | succ k => exact z_lt_psi _ _ _
  refine ⟨isOT_psi_iff.mpr ⟨rfl,hu,rfl,z_le _,?_⟩,hl⟩
  intro t ht
  rw [Mountain.upper,comps,if_neg (by simp [lt_z_false]),comps,List.append_nil] at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hl
  apply lt_of_lt_of_le _ (upper_ge _)
  rcases List.mem_append.mp ht with ht|ht
  · exact (by decide : ∀ t ∈ comps z Lift.W, t < Lift.W) _ (comps_mulT k _ ht)
  exact (by decide : ∀ t ∈ comps z wT, t < Lift.W) _ ht


theorem core_ready (k m : Nat) : Ready (core k m) := (pile_ready k).tower m

theorem core_mass (k m : Nat) : ∀ q ∈ summands (core k m), Lift.W ≤ q := by
  cases m with
  | succ m => intro q h;rw [List.mem_singleton.mp h];exact upper_ge _
  | zero =>
    change ∀ q ∈ summands (mulT Lift.W k), _
    induction k with
    | zero => intro q h;contradiction
    | succ k ih =>
      intro q h
      rw [mulT,summands_app] at h
      rcases List.mem_append.mp h with h|h
      · exact (List.mem_singleton.mp h).symm.le
      exact ih q h

theorem cap_ready (k m : Nat) (hr : r ≤ 1) : Ready (capArg k m r) := by
  apply (core_ready k m).withSmall hr (core_mass k m)
  cases m with
  | zero =>
    cases k with
    | zero => interval_cases r <;> decide
    | succ k => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
  | succ m =>
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(core_ready k m).lt.trans_le (le_app_self _ _)⟩))

theorem capped_ot (n k i : Nat) (hr : r ≤ 1) : isOT (cappedValue n k i r) = true :=
  ((cap_ready k (n-i) hr).tower i).ot

theorem tag_ot (n k : Nat) : isOT (tagValue n k) = true := (core_ready k n).ot

theorem cap_gt (hi : i ≤ n) (k r : Nat) : tagValue n k < cappedValue n k i r := by
  have he (l : Nat) : core k (n-i+l) < tower wT (capArg k (n-i) r) l := by
    induction l with
    | zero => exact lt_app_of (by simp [Om])
    | succ l ih => exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih⟩))
  have hh := he (i+1)
  rw [← Nat.add_assoc,Nat.sub_add_cancel hi] at hh
  exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,hh⟩))

theorem row_lt (n k : Nat) : cappedValue n k n 1 < tagValue n (k+1) := by
  refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ?_ (n+1)⟩)
  rw [capArg,Nat.sub_self,show core k 0 = pile k from rfl,pile,pile,mulT_succ']
  exact (app_lt_app_left_iff _).mpr (small le_rfl)

theorem tag_mono (n : Nat) : StrictMono (tagValue n) := by
  intro i j h
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (pile_inc h) (n+1)⟩)

#print axioms capped_ot
#print axioms row_lt
end Ytosk.Inverse.Index.OmegaTower.Bundle

