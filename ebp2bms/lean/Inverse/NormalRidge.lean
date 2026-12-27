import Inverse.NormalResolve

/-! # The entire interval ending at (110)(221), for every high prefix -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}

theorem single_frame (hl : a < idx r) (ho : isOT (node r y) = true)
    (hp : isOT (psi a (feed a z r y) z) = true) : Frame a z z r y :=
  ⟨ho,hp,ho,ho,fun h => (h rfl).elim,fun _ _ _ he => (hl.ne he).elim⟩

theorem climb_flight (r n : Nat) :
    Piece r (r+1) (flight r (n+2)) (Om (natT (r+n+2))) := by
  induction n generalizing r with
  | zero =>
    rw [flight_succ,flight_succ]
    have hl : idx r < idx (r+1) := Strip.mono (by omega)
    have he : feed (idx r) z (r+1) z = node (r+1) z := by
      unfold feed step; rw [if_neg (by simp [lt])];rfl
    have ht : isOT (node (r+1) z) = true := isOT_om.mpr (isOT_natT _)
    have hp : isOT (node r (feed (idx r) z (r+1) z)) = true := by
      rw [he];exact Levels.node_ot r _
    have hg := Run.attach (d := r+2) .nil .nil (single_frame hl ht hp)
    rw [he] at hg
    exact ⟨_,_,rfl,hg,Levels.node_ot r _⟩
  | succ n ih =>
    rw [flight_succ]
    have hh := ih (r+1)
    rw [show r+1+n+2 = r+(n+1)+2 by omega] at hh
    obtain ⟨L,x,he,hr,ho⟩ := hh
    rw [he]
    have hl : idx r < idx (r+1) := Strip.mono (by omega)
    have hv := erase (r := r) (s := r+1) (by omega) (z_lt_psi _ _ _) (cut_Om (by omega)) ho
    have hv := (normalize r ho).symm.trans hv
    have hf : feed (idx r) z (r+1) (Om (natT (r+(n+1)+2))) = Om (natT (r+(n+1)+2)) :=
      (psi.inj hv).2.1
    have hp : isOT (node r (feed (idx r) z (r+1) (Om (natT (r+(n+1)+2))))) = true := by
      rw [hf];exact Levels.node_ot r _
    have hg := Run.attach .nil hr (single_frame hl ho hp)
    rw [hf] at hg
    exact ⟨_,_,rfl,hg,Levels.node_ot r _⟩

theorem stair_piece (n : Nat) : Piece 0 1 (stairs (n+2)) (Om (natT (n+2))) := by
  have h := climb_flight 0 n
  rw [Nat.zero_add n] at h
  exact h

theorem stair_rep (P : Mat) (b : T) (n : Nat) :
    Rep P b (P ++ stairs (n+2)) (Low.val b (Om (natT (n+2)))) := by
  have h := (Outer.nil.piece (P := P) (b := b) (stair_piece n))
  rw [List.append_nil,app_z_right] at h
  exact h

theorem stair_tree (h : Gaps.High P) (n : Nat) :
    Tree (P ++ stairs (n+2)) (Low.val (Snoc.arg P) (Om (natT (n+2)))) :=
  (resolve (D := ⟨_,stairs_std h _⟩) ⟨h.base.seed,rfl⟩ h.large (stair_rep _ _ _) (stairs_ot h _)).1

#print axioms stair_tree
end Ytosk.Inverse.Normal

namespace Ytosk.Inverse.Ridge
open T Forest Graft Relation
open Stack (Tree Roots)
open Levels (stairs stairs_eq stairs_ot)
open Normal (Rep)
variable {P : Mat}

theorem solved (h : Gaps.High P) :
    Normal.Solved P (Snoc.arg P) ⟨_,h.next⟩ (ceiling (Snoc.arg P)) := by
  apply Normal.solved_seq (limit_atomic h.base.seed.atomic).1
    (limit_roots h.large h.base.seed (h.big _) h.next) (limit_cof _)
  · intro n
    have he : expand (limit P) (n+2) = P ++ stairs (n+2) := stairs_eq _ _
    change ∃ t, Rep _ _ (expand (limit P) _) t ∧ _
    rw [he]
    refine ⟨_,Normal.stair_rep _ _ _,stairs_ot h _,?_,?_⟩
    · rw [← limit_fs]; exact (increasing _ (by omega : n < n+2)).le
    rw [← limit_fs];exact (Normal.omega_ot (ceiling_ot h.large h.base.seed (h.big _)) (limit_cof _) _).2
  intro E _ _ he ho
  exact (Normal.resolve ⟨h.base.seed,rfl⟩ h.large he ho).1

theorem tree (h : Gaps.High P) : Tree (limit P) (ceiling (Snoc.arg P)) := (solved h).1

theorem range (h : Gaps.High P) : Low.Range P (limit P) := by
  intro E hc hp he
  let D : trio.State := ⟨_,h.next⟩
  rcases (Criterion.lex_le (A := E) (B := D) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    change Snoc.Ready (limit P)
    refine ⟨?_,?_⟩
    · unfold Certified;rw [value h];exact tree h
    rw [limit_raw h.base.seed (h.big _) h.next]
    exact isOT_arg (ceiling_ot h.large h.base.seed (h.big _))
  obtain ⟨B,hb,_,v,hv,ho⟩ := (solved h).2 E hc.1 hp hh
  exact Normal.range (D := B) ⟨h.base.seed,rfl⟩ h.large hv ho E hc hp (Criterion.not_lex hb)

#print axioms tree
#print axioms range
end Ytosk.Inverse.Ridge
