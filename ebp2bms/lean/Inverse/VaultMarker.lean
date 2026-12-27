import Inverse.VaultReplay

/-! # A common standard extension after every nonempty marker of SRO -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Markers (A)
open Principal (standard)
variable {P M N : Mat} {k i : Nat}

theorem after_stem (k : Nat) : standard ((A k).1 ++ headM) := by
  let N := expand (Groups.stem (k+1)) 2
  have hs : standard N := ⟨.exp _ (Gaps.stem_state _).1,expand_ne_SRO (Gaps.stem_state _).1 _⟩
  have ht : N.take (A k).1.length = (A k).1 := by
    obtain ⟨W,he⟩ := expansion_prefix (Groups.stem (k+1)) (by decide : 1 ≤ 2)
    have h1 : expand (Groups.stem (k+1)) 1 = (A k).1 := by
      rw [expand_one,Gaps.stem_eq];simp [Markers.A]
    rw [h1] at he
    unfold N
    rw [he,List.take_left]
  have hp : (A k).1.length = Strip.span (k+1) := by
    rw [← Locate.whole,Mlen_length,Strip.span];omega
  have h := Strip.pattern (k+1) 2
  have hb : (A k).1.length+2 < N.length := by
    unfold N
    rw [hp,h.len,Strip.start,Strip.span];omega
  have hc (j : Nat) (hj : j ≤ 2) : col N ((A k).1.length+j) =
      ((bcol j).1+1,(bcol j).2.1+1,(bcol j).2.2) := by
    rw [hp,← show Strip.start (k+1) 1 = Strip.span (k+1) from Nat.one_mul _]
    exact h.atCol 1 (by decide) j (by unfold Strip.span;omega)
  have h1 := (Sibling.extend hs ht (by omega) (hc 0 (by decide))).1
  have h2 := (Sibling.extend hs h1 (by omega) (hc 1 (by decide))).1
  have h3 := (Sibling.extend hs h2 hb (hc 2 le_rfl)).2
  rw [List.append_assoc,List.append_assoc] at h3
  exact h3

theorem middle (k : Nat) (hs : standard ((A k).1 ++ baseM ++ [(3,1,0)])) :
    standard ((A k).1 ++ baseM ++ payload) := by
  let R := (A k).1 ++ baseM
  let N := cap R 3
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N R.length = (3,1,0) := Blocks.col_right _ [(3,1,0)] 0
  obtain ⟨q,hq⟩ := par1_exists hi.e00 hi.r01 (by rw [e1_of_col hc];decide : 0 < entry N 1 R.length)
  have hlow := pred_level hi hq
  rw [e1_of_col hc] at hlow
  have hx := par_lt _ _ _ _ hq
  have hz : q = 0 := by
    rw [← entry_take _ _ hx,show N.take R.length = R from List.take_left] at hlow
    by_cases hl : q < (A k).1.length
    · rw [← entry_take _ _ hl,show R.take (A k).1.length = (A k).1 from List.take_left] at hlow
      rw [← Locate.whole,Mlen_length] at hl
      rw [← Locate.whole,Mlen_e1 hl] at hlow
      split at hlow <;> omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    change (A k).1.length+i < ((A k).1++baseM).length at hx
    rw [List.length_append,show baseM.length = 3 from rfl] at hx
    have he : col R ((A k).1.length+i) = col baseM i := Blocks.col_right _ _ i
    rw [e1_of_col he] at hlow
    have h3 : i < 3 := by omega
    interval_cases i <;> contradiction
  subst q
  have ht : standard (expand N 2) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have h1 : expand N 1 = R := by rw [expand_one];simp [N,cap]
  rw [Pier.cap_step hq hs 1,h1] at ht
  have he : (A k).1.take 3 = Mlen 3 := by
    rw [← Locate.whole,Mlen_take (by omega)]
  obtain ⟨L,hL⟩ : ∃ L, R = Mlen 3 ++ L := by
    refine ⟨(A k).1.drop 3 ++ baseM,?_⟩
    rw [← he,← List.append_assoc,List.take_append_drop]
  have hh : Groups.liftBy 3 R = payload ++ Groups.liftBy 3 L := by
    rw [hL,Groups.lift_shift,Groups.lift_shift,TRIO.shiftr01,List.map_append];rfl
  rw [hh,← List.append_assoc] at ht
  have hf := Sibling.take (i:=(R++payload).length) ht
  rw [List.take_left] at hf
  exact hf

theorem suffix_standard (k : Nat) : standard ((A k).1 ++ suffix) :=
  second_leg (middle k (first_leg (after_stem k)))

#print axioms suffix_standard
end Ytosk.Inverse.Vault.Replay
