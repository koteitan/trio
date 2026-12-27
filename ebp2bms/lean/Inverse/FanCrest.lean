import Inverse.FanWall

/-! # Expanding the first empty marker after any number of pairs -/
namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open March (rises_next rises_end)
open Mountain (Between)
open March (mass peak_mono peak_node)

theorem feed_eq (ha : a < idx r) :
    feed a z r (peak m s) = peak m s :=
  Ramp.high_feed (mass_high (mass _ _) _) ha (peak_node _ _ _)

theorem cross (ha : a < idx r) (hn : r < s+1) (ho : isOT (psi a (peak m (s+1)) z) = true) :
    Edge a (peak m r) (peak m r) r (peak m (s+1)) := by
  have hl := peak_mono m hn
  refine .inr ⟨mass _ _,ha,⟨hl,March.prior_ot _ _,mulT ridge m,prior (s+1),rfl,rfl,?_,s,le_rfl⟩,
    peak_node _ _ _,by rw [feed_eq ha];exact ho,March.ordered _ _ _ _,peak_node _ _ _,
    fun h => (h rfl).elim,fun _ _ _ h => (ha.ne h).elim⟩
  exact March.peak_mono 0 hn

theorem rises (g : T) (m d r n : Nat) : ∃ x, Run g (idx r) (d+1)
    (March.chain (d+1) (r+1) (m+1) ++ March.rises (d+1) (r+2) (m+1) [] n)
    x (peak m (r+1+n)) := by
  induction n generalizing d r with
  | zero => rw [show March.rises _ _ _ [] 0 = [] from rfl,List.append_nil];exact ⟨_,.peak⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih (d+1) (r+1)
    have ha : idx r < idx (r+1) := Strip.mono (by omega)
    rw [show r+1+1+n = r+1+n+1 by omega] at h
    have hn : r+1 < r+1+n+1 := by omega
    have h' := (Run.peak (m := m) (r := r) (d := d+1)).attach h (cross ha hn (peak_node _ _ _))
    rw [reset ha (peak_mono m hn),feed_eq ha] at h'
    rw [rises_next]
    simp only [March.unit,row,List.flatMap_nil,List.append_nil,List.cons_append]
    exact ⟨_,h'⟩

theorem first_eq (A : Mat) (d r m n : Nat) :
    expand (A ++ block r d (face (d+1) r m 0)) n =
      A ++ March.rises d (r+1) (m+1) [] n := by
  simpa [block,face,March.unit,Mountain.bare,row] using
    (March.expand_rises A d (r+1) (m+1) n (L := []) (by simp [Groups.Sound]))

theorem between (A : Mat) (d r m n : Nat) :
    Between (A ++ block r d (face (d+1) r m 0)) (A ++ March.rises d (r+1) (m+1) [] (n+1)) n := by
  refine ⟨[],March.unit (d+(n+1)) (r+1+(n+1)) (m+1) [],?_,?_⟩
  · rw [first_eq,List.append_nil]
  rw [first_eq,rises_end,List.append_assoc]

theorem snow_zero (m : Nat) : snow m 0 = mulT ridge (m+1) := cost_nil _

theorem snow_fs (m n : Nat) : fs (snow m 0) (natT (n+2)) = peak m (n+1) := by
  rw [snow_zero,mulT_succ',fs_app _ (by simp [ridge,upper])]
  change app _ (fs (upper Lift.W) _) = _
  rw [upper,(omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl

theorem crest_wall (hp : Run g a d L x b) (hf : Edge a x b r (snow m 0)) :
    Wall g a d (L ++ block r d (face (d+1) r m 0)) (feed a b r (snow m 0)) := by
  have hc : cof (snow m 0) = .omega := by
    rw [snow_zero,mulT_succ',cof_app _ (show ridge ≠ z by decide)];rfl
  have hc' : cof (feed a b r (snow m 0)) = .omega := by
    rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he,cof_app _ (by simp)]
      exact (omega_psi _ hc 0).1
    rw [feed,he];exact hc
  refine ⟨hc',Nested.increasing hc',?_⟩
  intro n
  have hs : Aligned (idx r) (snow m 0) (fs (snow m 0) (natT (r+n+2))) := by
    rw [snow_fs,snow_zero]
    exact .inr ⟨mass_high (mult_mass _) _,mass_high (mass _ _) _⟩
  obtain ⟨_,hf',he,ha⟩ := hf.aligned hc hs (by omega)
  refine ⟨r+n+2,L++March.rises d (r+1) (m+1) [] (n+1),by omega,?_,by rw [he];exact ha,?_⟩
  · rw [he,snow_fs,rises_next]
    rw [snow_fs,show r+n+1 = r+1+n by omega] at hf'
    obtain ⟨_,hu⟩ := rises g m d r n
    simpa [March.unit,row,show r+n+1 = r+1+n by omega] using (hp.attach hu hf').body
  intro P;rw [← List.append_assoc,← List.append_assoc];exact between ..

theorem face_wall (hp : Run g a d L x b) (hf : Edge a x b r (snow m k)) :
    Wall g a d (L ++ block r d (face (d+1) r m k)) (feed a b r (snow m k)) := by
  cases k with
  | zero => exact crest_wall hp hf
  | succ => exact snow_wall hp hf

#print axioms face_wall
end Ytosk.Inverse.Fan
