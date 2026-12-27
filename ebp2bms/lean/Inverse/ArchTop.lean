import Inverse.ArchDiagonal

/-! # Closed interval through 000 111 210 200 200 -/
namespace Ytosk.Inverse.Arch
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
open Fan (read_base)
open Weak.Upper (threshold)
open Ramp (prior ridge)
open March (Read base)
variable {k n h : Nat} {m : Count} {D E : trio.State} {L S U V : Cargo} {P M Q : Mat} {x b y t : T}

theorem tail_read (m : Count) : Read 0 0 (chain 1 0 (inc m) ++ [(1,1,1)]) (amount (inc m)) := by
  have ht := row_read m 0
  rw [snow_zero] at ht
  exact ht

theorem tail_roots (m : Count) : Roots (tail (inc m)) (mark m) :=
  (tail_read m).roots (before _) (mult_root _)

theorem first_rep (m : Count) (n : Nat) :
    Rep (line (inc m)) (peak m 0) (expand (tail (inc m)) (n+2)) (psi z (peak m (n+1)) z) := by
  obtain ⟨_,h⟩ := runs (peak m 0) m 1 0 n
  rw [show 0+1+n = n+1 by omega] at h
  have ha : z < idx 0 := by decide
  have hn : 0 < n+1 := by omega
  have hh := (Run.root (g := peak m 0) (d := 1) (prior_ot _ _)).attach h
    (cross ha hn (prior_ot _ _))
  rw [Mountain.reset ha (peak_mono m hn),feed_eq ha] at hh
  rw [expand_tail,rises_next]
  exact ⟨_,_,hh.body,by simp [unit,row],rfl⟩

theorem tail_solved (hb : FullLine m) :
    Solved (line (inc m)) (Rep (line (inc m)) (peak m 0)) (tailState (inc m)) (mark m) := by
  apply Scheme.solved_seq (tail_read m).atomic.1 (tail_roots m) (mark_limit m)
  · intro n
    have hx := Nested.increasing (mark_limit m) (by omega : n < n+2)
    have ht := (omega_ot (show isOT (mark m) = true from mult_root _) (mark_limit m) (n+2)).2
    dsimp only at hx
    rw [seq m (n+1)] at hx ht
    exact ⟨_,first_rep m n,prior_ot _ _,hx.le,ht⟩
  intro E _ t h ho
  exact (resolve (D := E) hb.1 h ho).1

theorem begin_line (hb : FullLine m) : Begun m := by
  have hh := tail_solved hb
  have hv : After.Base (tail (inc m)) (amount (inc m)) :=
    read_base (tail_read m) hh.1 (mult_mass m).mem
  exact ⟨hv,extend_range hh (Low.Range.seed hv.seed) hb.2 (fun _ _ _ he ho => Arch.range hb.1 he ho)⟩

theorem ready_pairs (hb : Ready (start h)) (n : Nat) : Ready ⟨h,n⟩ := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    refine ⟨?_,hb.2⟩
    rw [BegunAt,if_neg (by simp)]
    exact begin_line (full_line ih)

def apex (h : Nat) := psi z (mulT threshold (h+1)) z

theorem triple_read (h : Nat) : Read 0 0 (chain 1 0 (start (h+1))) (mulT threshold (h+1)) := by
  have ht := plain_read h 0
  rw [plainArg,show bare 0 = [] from rfl,cost_nil,amount_start,train,
    show row 1 0 [] = [] from rfl,List.append_nil] at ht
  exact ht

theorem triple_roots (h : Nat) : Roots (line (start (h+1))) (apex h) :=
  (triple_read h).roots (std _) (triples_root _)

theorem apex_cof (h : Nat) : cof (apex h) = .omega := by
  rw [apex,mulT_succ']
  exact (omega_psi _ (by rw [cof_app _ (by decide : threshold ≠ z)];rfl) 0).1

theorem apex_seq (h n : Nat) : fs (apex h) (natT n) = psi z (amount ⟨h,n⟩) z := by
  rw [apex,mulT_succ',(omega_psi _ (by rw [cof_app _ (by decide : threshold ≠ z)];rfl) _).2,
    fs_app _ (by decide),Grove.Peak.sequence];rfl

theorem sandwich (h n : Nat) :
    fs (apex h) (natT n) < value ⟨h,n⟩ ∧ value ⟨h,n⟩ < fs (apex h) (natT (n+1)) := by
  rw [apex_seq,apex_seq,show amount ⟨h,n+1⟩ = _ from amount_inc ⟨h,n⟩]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_z_right _).symm.trans_lt
    ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))⟩),wrap_lt _ (March.prior_lt _)⟩

def Lines (h : Nat) (M : Mat) (t : T) := ∃ n, M = line ⟨h,n+1⟩ ∧ t = value ⟨h,n⟩

theorem triple_solved (hb : Ready (start h)) :
    Solved highM.1 (Lines h) (lineState (start (h+1))) (apex h) := by
  apply Scheme.solved_seq (atomic _).1 (triple_roots _) (apex_cof h)
  · intro n
    change ∃ t, Lines h (expand (line (start (h+1))) (n+2)) t ∧ _
    rw [descend]
    have hx := sandwich h (n+1)
    exact ⟨_,⟨n+1,rfl,rfl⟩,prior_ot _ _,((Nested.increasing (apex_cof _) (Nat.lt_succ_self n)).trans hx.1).le,
      hx.2.trans (omega_ot (triple_roots h).ot (apex_cof _) _).2⟩
  rintro E _ _ ⟨n,he,rfl⟩ _
  rw [he];exact (full_line (ready_pairs hb n)).1.seed.tree

theorem ready_start (h : Nat) : Ready (start (h+1)) := by
  refine ⟨?_,Nat.succ_pos _⟩
  rw [BegunAt,if_pos (by rfl),amount_start]
  induction h with
  | zero =>
    exact ⟨read_base (triple_read 0) Fan.summit_tree (triples_mass 0).mem,Fan.full_range⟩
  | succ h ih =>
    have hb : Ready (start (h+1)) := ⟨by rw [BegunAt,if_pos (by rfl),amount_start];exact ih,Nat.succ_pos _⟩
    have hh := triple_solved hb
    have hv := read_base (triple_read (h+1)) hh.1 (triples_mass _).mem
    refine ⟨hv,extend_range hh (Low.Range.seed hv.seed) (Low.Range.refl _) ?_⟩
    rintro E _ _ ⟨n,he,rfl⟩ _
    rw [he];exact (full_line (ready_pairs hb n)).2

theorem line_tree (h n : Nat) : Tree (line ⟨h+1,n+1⟩) (value ⟨h+1,n⟩) :=
  (full_line (ready_pairs (ready_start h) n)).1.seed.tree

theorem tail_tree (h n : Nat) : Tree (tail ⟨h+1,n+1⟩) (mark ⟨h+1,n⟩) :=
  (begin_line (full_line (ready_pairs (ready_start h) n))).1.seed.tree

theorem triples_tree (h : Nat) : Tree (line (start (h+1))) (apex h) := by
  have hh := (ready_start h).1
  rw [BegunAt,if_pos (by rfl),amount_start] at hh
  exact hh.1.seed.tree

#print axioms tail_tree
#print axioms triples_tree


theorem summit_roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 5 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

theorem summit_seq (h : Nat) : fs ceiling (natT (h+1)) = apex h := by
  rw [ceiling,(omega_psi z (show cof (upper (app (app Lift.W one) one)) = .omega by decide) _).2,
    upper,fs_succ_arg];rfl

def Tops (M : Mat) (t : T) := ∃ h, M = line (start (h+1)) ∧ t = apex h

theorem solved : Solved highM.1 Tops summit ceiling := by
  have hc : cof ceiling = .omega := by decide
  apply Scheme.solved_seq (by decide) summit_roots hc
  · intro n
    change ∃ t, Tops (expand summit.1 (n+2)) t ∧ _
    rw [child]
    have ht := omega_ot summit_roots.ot hc (n+2)
    have hh := Nested.increasing hc (by omega : n < n+2)
    dsimp only at hh
    rw [summit_seq] at ht hh
    exact ⟨_,⟨n+1,rfl,rfl⟩,ht.1,hh.le,ht.2⟩
  rintro E _ _ ⟨h,he,rfl⟩ _
  rw [he];exact triples_tree _

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  refine extend_range solved ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
    (Low.Range.refl _) ?_
  rintro E _ _ ⟨h,he,rfl⟩ _
  have hb := (ready_start h).1
  rw [BegunAt,if_pos (by rfl)] at hb
  rw [he];exact hb.2

#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Arch

