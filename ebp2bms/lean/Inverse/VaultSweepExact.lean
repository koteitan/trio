import Inverse.VaultSweepCases

/-! # Exactly which matrices survive a finite sweep -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


def Clean (M : Mat) : Prop :=
  ∀ i, i < M.length → col M i ≠ (1,0,0) ∧ (0 < i → 0 < entry M 0 i)

theorem push (hc : c.Valid) (h : Clean c.lower) (hk : keep c.pivot = true) : Clean c.pivot := by
  intro i hi
  have he : c.pivot.take c.size = c.lower := by
    rw [Cursor.pivot,List.take_take,Nat.min_eq_left (by omega)];rfl
  have hl := hc.pivot_len
  rcases lt_or_ge i c.size with hh|hh
  · rw [← he] at h
    have hx := h i (by rw [List.length_take];omega)
    rwa [col_take _ hh,entry_take _ _ hh] at hx
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,hl,Nat.add_sub_cancel] at hk
  rw [show i = c.size by omega]
  exact ⟨hk.1,fun _ => hk.2 (by omega)⟩

theorem clean (hc : c.Valid) (hh : Clean c.lower) (h : M ∈ scan P n c f) :
    M ≠ [] ∧ Clean M := by
  induction f generalizing c with
  | zero => simp [scan] at h
  | succ f ih =>
    rw [scan] at h
    split at h
    · rcases List.mem_append.mp h with hl|hr
      · split at hl
        · exact ih (hc.left (by assumption)) (by rw [hc.left_lower];exact hh) hl
        contradiction
      split at hr
      · rename_i hk
        have hu := push hc hh hk
        have hv : Clean c.right.lower := by rw [hc.right.2];exact hu
        split at hr
        · rcases List.mem_cons.mp hr with rfl|hr
          · exact ⟨List.length_pos_iff.mp (by rw [hc.pivot_len];omega),hu⟩
          exact ih hc.right.1 hv hr
        exact ih hc.right.1 hv hr
      contradiction
    contradiction

theorem mem_iff : M ∈ list P n ↔
    standard M ∧ Atomic M ∧ (∀ i, i < M.length → col M i ≠ (1,0,0)) ∧
    M.length ≤ n ∧ P M = true := by
  constructor
  · intro h
    obtain ⟨hs,hl,hp⟩ := spec Cursor.initial h
    obtain ⟨hne,hc⟩ := clean Cursor.initial (by
      change Clean []
      intro i hi;contradiction) h
    exact ⟨hs,⟨hne,fun i hi he => (hc i he).2 hi⟩,fun i hi => (hc i hi).1,hl,hp⟩
  rintro ⟨hs,ha,hf,hl,hp⟩
  exact covers hs ha hf hp hl

theorem monotone (h : M ∈ remain k) (hk : k ≤ n) : M ∈ remain n := by
  obtain ⟨hs,ha,hf,hl,hp⟩ := mem_iff.mp h
  exact covers hs ha hf hp (hl.trans hk)

theorem empty_iff : remain n = [] ↔
    ∀ M, standard M → Atomic M → (∀ i, i < M.length → col M i ≠ (1,0,0)) →
      M.length ≤ n → potential M = true → localTest M = true := by
  constructor
  · intro h M hs ha hf hl hp
    cases he : localTest M with
    | true => rfl
    | false =>
      have hm : M ∈ remain n := covers hs ha hf (by simp [hp,he]) hl
      rw [h] at hm;contradiction
  intro h
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro M hm
  obtain ⟨hs,ha,hf,hl,hp⟩ := mem_iff.mp hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  exact Bool.false_ne_true (hp.2.symm.trans (h _ hs ha hf hl hp.1))

#print axioms mem_iff
#print axioms empty_iff
end Ytosk.Inverse.Vault.Sweep
