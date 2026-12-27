import Inverse.FanDeck

/-! # The closed interval through (000)(111)(210)(200) -/
namespace Ytosk.Inverse.Fan
open T Levels Forest Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open Mountain (Cargo box upper weight row shelf fs_W upper_limit upper_succ upper_fs
  repeated_weight repeated_row box_step bare)
open Dock (Result extend_range)
open BMRank (rank)
open March (carry line tail mark peak)
variable {k n m : Nat} {D E : trio.State} {L S U V : Cargo} {P M Q : Mat} {x b y t : T}

open March (value mark_limit line_roots tail_roots line_read tail_read prior_ot peak_mono peak_node)
abbrev summit := March.top
abbrev ceiling := March.ceiling
def lineState (m : Nat) : trio.State := ⟨line (m+1),March.std _⟩
def tailState (m : Nat) : trio.State := ⟨tail m,March.before _⟩
def FullLine (m : Nat) := Result (line (m+1)) (peak m 0)

theorem first_rep (m n : Nat) :
    Rep (line (m+1)) (peak m 0) (expand (tail m) (n+2)) (psi z (peak m (n+1)) z) := by
  obtain ⟨_,h⟩ := rises (peak m 0) m 1 0 n
  rw [show 0+1+n = n+1 by omega] at h
  have ha : z < idx 0 := by decide
  have hn : 0 < n+1 := by omega
  have hh := (Run.root (g := peak m 0) (d := 1) (prior_ot _ _)).attach h
    (cross ha hn (prior_ot _ _))
  rw [Mountain.reset ha (peak_mono m hn),feed_eq ha] at hh
  rw [March.expand_tail,March.rises_next]
  exact ⟨_,_,hh.body,by simp [March.unit,row],rfl⟩

theorem tail_solved (hb : FullLine m) :
    Solved (line (m+1)) (Rep (line (m+1)) (peak m 0)) (tailState m) (mark m) := by
  apply Scheme.solved_seq (tail_read m).atomic.1 (tail_roots m) (mark_limit m)
  · intro n
    have hx := Nested.increasing (mark_limit m) (by omega : n < n+2)
    have ht := (omega_ot (show isOT (mark m) = true from March.mult_root _) (mark_limit m) (n+2)).2
    dsimp only at hx
    rw [March.seq m (n+1)] at hx ht
    exact ⟨_,first_rep m n,prior_ot _ _,hx.le,ht⟩
  intro E _ t h ho
  exact (resolve (D := E) hb.1 h ho).1

theorem begin_line (hb : FullLine m) : Begun m := by
  have hh := tail_solved hb
  have hv : After.Base (tail m) (mulT Ramp.ridge (m+1)) :=
    read_base (tail_read m) hh.1 (mult_mass m).mem
  exact ⟨hv,extend_range hh (Low.Range.seed hv.seed) hb.2 (fun _ _ _ he ho => Fan.range hb.1 he ho)⟩

def Stage (m : Nat) (M : Mat) (t : T) := M = tail m ∧ t = mark m ∨ Represents m M t

theorem stage (hb : Begun m) (h : Stage m D.1 t) (ho : isOT t = true) :
    Tree D.1 t ∧ Low.Range highM.1 D.1 := by
  rcases h with ⟨he,rfl⟩|⟨L,h,he,rfl⟩
  · rw [he];exact ⟨hb.1.seed.tree,hb.2⟩
  obtain ⟨hv,hr⟩ := resolve_deck hb h he ho
  exact ⟨hv.seed.tree,hr⟩

theorem next_stage (m j : Nat) (ht : Tree (expand (line (m+2)) (j+1)) (March.diag m j)) :
    Stage m (tail m ++ liftBy 2 (expand (line (m+2)) (j+1))) (March.diag m (j+1)) := by
  have hn : expand (line (m+2)) (j+1) ≠ [] := by rw [March.cap_step,tail];simp
  have ho := March.diag_ot m (j+1)
  rw [March.next_diag] at ho ⊢
  have hv := (Valid.nil m).more ht hn (by rw [cost_nil];exact isOT_arg ho)
  refine .inr ⟨_,⟨hv,by simp⟩,?_,?_⟩
  · rw [deck_snoc]
    simp [tail,deck,March.unit,box,row,line,March.base]
  rw [term,cost_more,cost_nil];rfl

theorem line_solved (hb : Begun m) :
    Solved highM.1 (Stage m) (lineState (m+1)) (value (m+1)) := by
  obtain ⟨ht,hh⟩ := Nested.cap_tree (D := lineState (m+1)) (A := tail m) (e := 2)
    (H := Stage m) (March.cap_eq m) (March.parent m) (March.big m) (line_roots (m+1))
    (March.seed m) (.inl ⟨rfl,rfl⟩) (next_stage m)
    (fun _ _ _ h ho => (stage hb h ho).1)
  exact Scheme.cap_solved (line_read (m+1)).atomic.1 ht hh

theorem full_line (m : Nat) : FullLine m := by
  induction m with
  | zero =>
    have hv : After.Base (line 1) (peak 0 0) :=
      read_base (line_read 0) Beacon.summit_tree (March.mass 0 0).mem
    exact ⟨hv,Beacon.full_range⟩
  | succ m ih =>
    have hb := begin_line ih
    have hh := line_solved hb
    have hv : After.Base (line (m+2)) (peak (m+1) 0) :=
      read_base (line_read (m+1)) hh.1 (March.mass _ _).mem
    exact ⟨hv,extend_range hh (Low.Range.seed hv.seed) (Low.Range.refl _)
      (fun _ _ _ he ho => (stage hb he ho).2)⟩

theorem line_tree (m : Nat) : Tree (line (m+1)) (value m) := (full_line m).1.seed.tree
theorem tail_tree (m : Nat) : Tree (tail m) (mark m) := (begin_line (full_line m)).1.seed.tree

theorem summit_roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 4 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

def Lines (M : Mat) (t : T) := ∃ m, M = line (m+1) ∧ t = value m

theorem solved : Solved highM.1 Lines summit ceiling := by
  have hc : cof ceiling = .omega := by decide
  apply Scheme.solved_seq (by decide) summit_roots hc
  · intro n
    change ∃ t, Lines (expand March.top.1 (n+2)) t ∧ _
    rw [March.child]
    refine ⟨_,⟨n+1,rfl,rfl⟩,prior_ot _ _,?_,(March.value_lt _).trans (March.below _)⟩
    have hl := Nested.increasing hc (Nat.lt_succ_self n)
    dsimp only at hl
    rw [March.top_seq] at hl
    exact (hl.trans (March.mark_lt _)).le
  rintro E _ _ ⟨m,he,rfl⟩ _
  rw [he];exact line_tree _

theorem summit_tree : Tree summit.1 ceiling := solved.1
theorem full_range : Low.Range highM.1 summit.1 := by
  refine extend_range solved ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
    (Low.Range.refl _) ?_
  rintro E _ _ ⟨m,he,rfl⟩ _
  rw [he];exact (full_line m).2

#print axioms line_tree
#print axioms tail_tree
#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Fan
