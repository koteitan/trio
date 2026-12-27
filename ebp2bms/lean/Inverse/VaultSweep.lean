import Inverse.VaultLayersCases

/-! # Enumerating standard matrices by final length without bounding intermediate expansions -/
namespace Ytosk.Inverse.Vault.Sweep
open T Forest Locate
open Principal (standard)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Replay
open BMRank (Correct rank)
variable {c : Cursor} {M : Mat} {i k n f : Nat} {P : Mat → Bool} {D : trio.State}


def keep (M : Mat) :=
  decide (col M (M.length-1) ≠ (1,0,0)) &&
  decide (1 < M.length → 0 < entry M 0 (M.length-1))

def scan (P : Mat → Bool) (n : Nat) (c : Cursor) : Nat → List Mat
  | 0 => []
  | f+1 =>
    if c.size < n then
      let V := c.pivot
      let l := if live V then scan P n c.left f else []
      let r := if keep V then
          let t := scan P n c.right f
          if P V then V :: t else t
        else []
      l ++ r
    else []

def list (P : Mat → Bool) (n : Nat) := scan P n Locate.start (budget n)

theorem keep_of (ha : Atomic M) (hu : ∀ i, i < M.length → col M i ≠ (1,0,0))
    (h : Between c M) (hc : c.Valid) (hs : standard M) (hl : TRIO.seqlex c.pivot M) :
    keep c.pivot = true := by
  obtain ⟨x,Q,he⟩ := (h.right hc hl).prefix hc.right.1 hs
  rw [hc.right.2] at he
  have hm : c.pivot.length ≤ M.length := by rw [he,List.length_append];omega
  have hn := hc.pivot_len
  have hg : c.pivot = M.take c.pivot.length := by conv => rhs;rw [he,List.take_left]
  generalize hz : c.pivot.length = j at hm hn hg ⊢
  simp only [keep,Bool.and_eq_true,decide_eq_true_eq,hz]
  rw [hg,col_take _ (by omega),entry_take _ _ (by omega)]
  exact ⟨hu _ (by omega),fun _ => ha.2 _ (by omega) (by omega)⟩

theorem present (hs : standard M) (ha : Atomic M) (hu : ∀ i, i < M.length → col M i ≠ (1,0,0))
    (hm : P M = true) (hl : M.length ≤ n)
    (hc : c.Valid) (h : Between c M) (hf : c.cost n ≤ f) : M ∈ scan P n c f := by
  induction f generalizing c with
  | zero => unfold Cursor.cost at hf;omega
  | succ f ih =>
    have hn := (h.room hc hs).trans_le hl
    rw [scan,if_pos hn]
    apply List.mem_append.mpr
    rcases TRIO.seqlex_total c.pivot M with he|he|he
    · right
      have hk : keep M = true := by
        have hsize := List.length_pos_iff.mpr ha.1
        simp only [keep,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨hu _ (by omega),fun _ => ha.2 _ (by omega) (by omega)⟩
      simp only [he,hk,hm,↓reduceIte,List.mem_cons,true_or]
    · right
      have hb := h.right hc he
      have hh := hc.right_cost ((hb.room hc.right.1 hs).trans_le hl)
      have hu' := ih hc.right.1 hb (by omega)
      simp only [if_pos (keep_of ha hu h hc hs he)]
      split <;> simp [hu']
    left
    obtain ⟨hu',hb⟩ := h.left hc hs he
    have hh := hc.left_cost hu' hn.le
    simp only [if_pos hu']
    exact ih (hc.left hu') hb (by omega)

theorem covers (hs : standard M) (ha : Atomic M) (hu : ∀ i, i < M.length → col M i ≠ (1,0,0))
    (hm : P M = true) (hl : M.length ≤ n) : M ∈ list P n := by
  have hb := Between.start ha.1
  exact present hs ha hu hm hl Cursor.initial hb
    (Cursor.initial.cost_bound ((hb.room Cursor.initial hs).trans_le hl))

theorem spec (hc : c.Valid) (h : M ∈ scan P n c f) :
    standard M ∧ M.length ≤ n ∧ P M = true := by
  induction f generalizing c with
  | zero => simp [scan] at h
  | succ f ih =>
    rw [scan] at h
    split at h
    · rename_i hn
      rcases List.mem_append.mp h with hl|hr
      · split at hl
        · exact ih (hc.left (by assumption)) hl
        contradiction
      split at hr
      · split at hr
        · rcases List.mem_cons.mp hr with rfl|hh
          · exact ⟨hc.pivot_std,by rw [hc.pivot_len];omega,by assumption⟩
          exact ih hc.right.1 hh
        exact ih hc.right.1 hr
      contradiction
    contradiction

#print axioms spec
#print axioms covers
end Ytosk.Inverse.Vault.Sweep
