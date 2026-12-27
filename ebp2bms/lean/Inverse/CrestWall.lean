import Inverse.CrestExpand

/-! # Cofinality when the last marker upgrades a leaf -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (upper reset)
open Climb (spike ramp)
variable {g a x y b : T} {r d n : Nat} {L : Mat}

theorem feed_eq {a : T} {r n : Nat} (ha : a < idx r) :
    feed a z r (spike n) = spike n := by
  apply high_feed _ ha (Climb.node_ot _ _)
  refine ⟨by simp [spike,upper],?_⟩
  intro q hq
  rw [List.mem_singleton.mp hq,show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
  exact ((Normal.small_node (r+1) z).trans_le (Mountain.upper_ge _)).not_gt

theorem edge {a : T} {r n : Nat} (ha : a < idx r) (hn : prior r < spike n)
    (ho : isOT (psi a (spike n) z) = true) : Edge a (prior r) (prior r) r (spike n) := by
  refine .inr ⟨prior_mass _,ha,⟨hn,prior_root _,z,_,rfl,rfl,hn,n,le_rfl⟩,Climb.node_ot _ _,by rw [feed_eq ha];exact ho,
    ?_,Climb.node_ot _ _,fun h => (h rfl).elim,fun _ _ _ h => (ha.ne h).elim⟩
  apply isOT_app_of (isOT_arg (prior_root _)) (Climb.node_ot _ _)
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact (Normal.small_node _ _).le.trans (Mountain.upper_ge _)

theorem rises (g : T) (d r n : Nat) : ∃ x, Run g (idx r) (d+1)
    (Climb.pair d r ++ ramp (d+1) (r+1) n) x (spike (r+n)) := by
  induction n generalizing d r with
  | zero => rw [ramp,List.append_nil]; exact ⟨_,.peak⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih (d+1) (r+1)
    have ha : idx r < idx (r+1) := Strip.mono (by omega)
    have hn : spike r < spike (r+1+n) := Climb.mono (by omega)
    have h' := (Run.peak (r := r) (d := d+1)).attach h (edge ha hn (Climb.node_ot _ _))
    rw [Mountain.reset ha hn,feed_eq ha] at h'
    rw [ramp,show r+n.succ = r+1+n by omega]
    exact ⟨_,h'⟩


theorem ridge_fs (n : Nat) : fs ridge (natT (n+2)) = spike n := by
  rw [ridge,upper,(omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl

theorem upper_high (r : Nat) (t : T) : High (idx r) (upper t) := by
  refine ⟨by simp [upper],?_⟩
  intro q hq
  rw [List.mem_singleton.mp hq,show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
  exact ((Normal.small_node (r+1) z).trans_le (Mountain.upper_ge _)).not_gt

theorem crest_wall (hp : Run g a d L x b) (hf : Edge a x b r ridge) :
    Wall g a d (L ++ block r d (crest (d+1) r)) (feed a b r ridge) := by
  have hc : cof ridge = .omega := rfl
  have hc' : cof (feed a b r ridge) = .omega := by
    rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he,cof_app _ (by simp)]
      exact (omega_psi _ hc 0).1
    rw [feed,he];exact hc
  refine ⟨hc',Nested.increasing hc',?_⟩
  intro n
  have hs : Aligned (idx r) ridge (fs ridge (natT (r+n+2))) := by
    rw [ridge_fs];exact .inr ⟨upper_high _ _,upper_high _ _⟩
  obtain ⟨_,hf',he,ha⟩ := hf.aligned hc hs (by omega)
  refine ⟨r+n+2,L++ramp d r (n+1),by omega,?_,by rw [he];exact ha,?_⟩
  · rw [he,ridge_fs,ramp]
    rw [ridge_fs] at hf'
    obtain ⟨_,hu⟩ := rises g d r n
    exact (hp.attach hu hf').body
  intro P;rw [← List.append_assoc,← List.append_assoc];exact between_crest ..

#print axioms crest_wall
end Ytosk.Inverse.Ramp

