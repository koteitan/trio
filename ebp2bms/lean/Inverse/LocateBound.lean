import Inverse.Locate

/-! # A bound on the cost of a successful prefix search -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
variable {f : Test} {c : Cursor}

theorem index_bound (h : standard M) (i : Nat) :
    entry M 0 i ≤ i ∧ entry M 1 i ≤ i ∧ entry M 2 i ≤ 1 := by
  have hs := (sInvX_std' h.1).resolve_left h.2
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hz := hs.z2 i
    by_cases he : entry M 0 i = 0
    · exact ⟨by omega,(hs.r01 _ he).trans_le (Nat.zero_le _),hz⟩
    have hi : 0 < i := by by_contra! hh;rw [Nat.eq_zero_of_le_zero hh,hs.e00] at he;contradiction
    obtain ⟨p,hp⟩ := par0_exists (M := M) (a := i) ⟨0,hi,by rw [hs.e00];omega⟩
    have ht := par_lt _ _ _ _ hp
    have := ih p ht
    have := hs.r0p i p hp
    have := hs.r1s i p hp
    omega

def width (n : Nat) := 2*(n+1)*(n+1)
def budget (n : Nat) := n * width n
abbrev Column := Nat × Nat × Nat
def score (n : Nat) (x : Column) := 2*(n+1)*x.1 + 2*x.2.1 + x.2.2
def fits (n : Nat) (x : Column) := x.1 ≤ n ∧ x.2.1 ≤ n ∧ x.2.2 ≤ 1

theorem score_bound {x : Column} (h : fits n x) : score n x < width n := by
  have := Nat.mul_le_mul_left (2*(n+1)) h.1
  unfold score width
  rw [Nat.mul_succ (2*(n+1))]
  unfold fits at h
  omega

theorem score_lt {x y : Column} (h : fits n x) (hh : TRIO.collt x y) : score n x < score n y := by
  unfold score
  unfold fits at h
  rcases hh with ht|⟨he,ht|⟨hh,ht⟩⟩
  · have hx := Nat.mul_le_mul_left (2*(n+1)) ht
    rw [Nat.mul_succ] at hx
    omega
  · rw [he];omega
  rw [he];omega

namespace Cursor
def last (c : Cursor) := col c.stream c.size
def cost (c : Cursor) (n : Nat) := (n-(c.size+1))*width n + score n c.last + 1

namespace Valid
variable (h : c.Valid)
include h

theorem fits_last (hn : c.size ≤ n) : fits n c.last := by
  have hi := index_bound (M := c.stream) ⟨.exp _ h.std,expand_ne_SRO h.std _⟩ c.size
  rw [last,fits,col_eq_entries]
  exact ⟨hi.1.trans hn,hi.2.1.trans hn,hi.2.2⟩

theorem left_drop (hl : Locate.live c.pivot) : TRIO.collt c.left.last c.last := by
  have hv := h.left hl
  have hx := hv.pivot_lt h.pivot_std.2
  rw [hv.push,h.left_lower] at hx
  change TRIO.seqlex (c.lower ++ [c.left.last]) c.pivot at hx
  have he : c.pivot = c.lower ++ [c.last] := h.push
  conv at hx => rhs;rw [he]
  rw [TRIO.seqlex_append_cancel] at hx
  exact hx.resolve_right (fun hh => seqlex_irrefl [] hh.2)

theorem left_cost (hl : Locate.live c.pivot) (hn : c.size ≤ n) : c.left.cost n < c.cost n := by
  have ht := score_lt ((h.left hl).fits_last hn) (h.left_drop hl)
  unfold cost
  rw [show c.left.size = c.size from rfl]
  omega

theorem cost_bound (hn : c.size < n) : c.cost n ≤ (n-c.size)*width n := by
  have hl := score_bound (h.fits_last hn.le)
  unfold cost
  rw [show n-c.size = n-(c.size+1)+1 by omega,Nat.succ_mul];omega

theorem right_cost (hn : c.right.size < n) : c.right.cost n < c.cost n := by
  have hh := h.right.1.cost_bound hn
  rw [show c.right.size = c.size+1 from rfl] at hh
  unfold cost at *
  omega
end Valid
end Cursor

theorem Visit.length (h : Visit f c M) (hc : c.Valid) : c.size < M.length := by
  induction h with
  | here => rw [hc.pivot_len];omega
  | left _ hl _ ih => exact ih (hc.left hl)
  | right _ _ ih => exact Nat.lt_of_succ_lt (ih hc.right.1)

theorem Visit.at_cost (h : Visit f c M) (hc : c.Valid) (hn : M.length ≤ n) :
    scan f c (c.cost n) = some M := by
  induction h with
  | @here c he => rw [Cursor.cost,scan,he]
  | @left c M he hl h ih =>
    have hv := hc.left_cost hl ((h.length (hc.left hl)).le.trans hn)
    have hh := ih (hc.left hl) hn
    rw [Cursor.cost,scan,he,if_pos hl]
    exact scan_stable hh (Nat.le_of_lt_succ hv)
  | @right c M he h ih =>
    have hv := hc.right_cost ((h.length hc.right.1).trans_le hn)
    have hh := ih hc.right.1 hn
    rw [Cursor.cost,scan,he]
    exact scan_stable hh (Nat.le_of_lt_succ hv)

theorem Found.within (h : Found f M) (hn : M.length ≤ n) : locate f (budget n) = some M := by
  rcases found_iff.mp h with ⟨he,rfl⟩|⟨he,h⟩
  · rw [locate,he]
  rw [locate,he]
  exact scan_stable (h.at_cost Cursor.initial hn) (Cursor.initial.cost_bound ((h.length Cursor.initial).trans_le hn))

theorem found_bounded : Found f M ↔ locate f (budget M.length) = some M :=
  ⟨fun h => h.within le_rfl,fun h => ⟨_,h⟩⟩

#print axioms found_bounded
end Ytosk.Inverse.Locate
