import Inverse.VaultGroups

/-! # Skipping a full list of 211 groups before looking for a failure -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace Peak
open Groups (pack pieces label)

def skip : Mat → Mat
  | [] => []
  | c::L => if c = (2,1,1) ∨ 3 ≤ c.1 then skip L else c::L

def rest (k : Nat) (M : Mat) :=
  match M.drop (1+3*k) with
  | (1,1,1)::L => skip L
  | L => L

theorem skip_shift (M N : Mat) : skip (TRIO.shiftr01 3 0 M ++ N) = skip N := by
  induction M with
  | nil => rfl
  | cons c M ih =>
    simp only [TRIO.shiftr01,List.map_cons,List.cons_append,skip,if_pos (Or.inr (Nat.le_add_left 3 _))]
    exact ih

theorem skip_pieces (L : List (Mat × T)) (M : Mat) : skip (pieces L ++ M) = skip M := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [pieces,List.flatMap_cons,Groups.piece,List.append_assoc,List.cons_append,skip,
      if_pos (.inl rfl),skip_shift]
    exact ih

theorem len (k : Nat) : (Snoc.first k).1.length = 1+3*k := by
  change (expand SRO k).length = _
  rw [expand_SRO_eq,Mlen_length]

theorem rest_low (he : D.1 = (Snoc.first k).1 ++ (1,1,0)::M) :
    rest k D.1 = (1,1,0)::M := by
  rw [rest,he,← len,List.drop_left]

theorem rest_high {W : List Mat} (he : D.1 = pack k W ++ M) :
    rest k D.1 = skip M := by
  rw [rest,he,Groups.pack,Groups.chain,Gaps.stem_eq,List.append_assoc,List.append_assoc,
    ← len,List.drop_left,List.singleton_append]
  exact skip_pieces _ _

def firstOK : Mat → Bool
  | [] => false
  | c::_ => decide (c = (1,1,0) ∨ c = (1,1,1) ∨ c = (2,0,0) ∨ c = (2,1,0))

def tailOK (k : Nat) (M : Mat) :=
  firstOK (rest k M) && Search.lex tailM (rest k M)

theorem tail_or_done (hc : Candidate k D) (hd : Inside k D.1) (ih : Earlier D) :
    tailOK k D.1 = true ∨ Correct D := by
  have hr : Limit.Core D := by
    have he : TRIO.seqlex Series.summit D.1 := by
      cases k with
      | zero => exact TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex Series.summit
          (bottom 0).1 = true)) hd.1
      | succ k =>
        have hm : rank (A 0) ≤ rank (A k) := by
          have hh : StrictMono (fun j => rank (A j)) :=
            strictMono_nat_of_lt_succ fun j => (left (j+1)).trans (right (j+1))
          exact hh.monotone (Nat.zero_le _)
        exact TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex Series.summit
          (A 0).1 = true)) (Peel.lex.mp ((hm.trans_lt (left (k+1))).trans (Peel.lex.mpr hd.1)))
    exact ⟨hc.regular.atomic,he,hc.regular.free,hc.regular.final⟩
  rcases hc.place with ⟨hk,_,Q,he,_⟩|⟨W,h,c,Q,he,hc⟩
  · left
    rw [tailOK,rest_low he,Bool.and_eq_true,Search.lex_iff]
    have hh := hd.1
    obtain _|k := k
    · contradiction
    change TRIO.seqlex ((Snoc.first (k+1)).1 ++ tailM) D.1 at hh
    rw [he,TRIO.seqlex_append_cancel] at hh
    exact ⟨rfl,hh⟩
  by_cases hh : TRIO.seqlex (pack k W ++ tailM) D.1
  · left
    rw [he,TRIO.seqlex_append_cancel] at hh
    have hs : skip (c::Q) = c::Q := by rcases hc with rfl|rfl|rfl|rfl <;> rfl
    rw [tailOK,rest_high he,hs,Bool.and_eq_true,Search.lex_iff,firstOK,decide_eq_true_eq]
    exact ⟨hc,hh⟩
  have hn : 0 < k ∨ W ≠ [] := by
    by_contra! hn
    obtain ⟨hk,rfl⟩ := hn
    rw [Nat.eq_zero_of_le_zero hk] at hd hh
    exact hh (TRIO.seqlex_trans (Search.lex_iff.mp (by decide : Search.lex
      (pack 0 [] ++ tailM) (bottom 0).1 = true)) hd.1)
  exact .inr (BMRank.of_tree (across_pack hr ih h hn hh).1)

def target (M : Mat) : Bool :=
  eligible M && (List.range ((M.length-2)/3+1)).any (fun k => level k M && tailOK k M)

/-- The bounds are needed only above the common suffix, even at prefixes
that contain arbitrarily many 211 groups. -/
theorem full_iff :
    Complete ↔ ∀ M, target M = true → ∀ n, ∃ j, witness M n j = true := by
  refine ⟨fun h M ht => complete_iff_witness.mp h M (Bool.and_eq_true_iff.mp ht).1,?_⟩
  intro h
  apply complete_by
  intro k D hd hc ih
  rcases tail_or_done hc hd ih with ht|ht
  · have hl := length_bound hc
    have hh : target D.1 = true := by
      simp only [target,Bool.and_eq_true,List.any_eq_true,List.mem_range]
      exact ⟨eligible_of hc hd,k,by omega,level_of hc hd,ht⟩
    have hm := witnessed.mp (h _ hh)
    apply BMRank.of_tree
    apply Forest.certify ih hc.regular.atomic _ hm
    rw [← Weak.atomic_root hc.regular.atomic D.2.1 D.2.2]
    exact hm.1
  exact ht

#print axioms tail_or_done
#print axioms full_iff
end Peak
end Ytosk.Inverse.Vault.Replay
