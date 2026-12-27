import Inverse.CrestWall

/-! # Successive empty markers following an upgraded pair -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (upper reset tags shelf shelf_gt shelf_cut bare bare_row bare_weight
  weight row Cargo Link Mass Between weight_mem)
variable {g a x y b : T} {r d n k s : Nat} {A L : Mat} {S : Cargo}

def rails (k : Nat) := duo ++ tags 1 0 (k+1)
def rows (d r k n : Nat) := repeatPart d (r+1) (rails k) n

theorem rails_ok (k : Nat) : ∀ q ∈ rails k, 0 < q.1 ∧ q.2.1 = 1 := by
  intro q h
  rcases List.mem_append.mp h with h|h
  · simp [duo] at h;rcases h with rfl|rfl <;> decide
  rw [(List.mem_replicate.mp h).2];decide

theorem face_eq (d r k : Nat) :
    face d r k = [(d,r+2,1),(d+1,r+2,0)] ++ tags d (r+1) (k+1) := by
  rw [face,bare_row,Mountain.tags_next];rfl

theorem face_next (d r k : Nat) :
    face d r (k+1) = face d r k ++ [(d,r+2,1)] := by
  rw [face_eq,face_eq,tags,List.replicate_succ',List.append_assoc];rfl

theorem part_rails (d r k : Nat) : part d (r+1) (rails k) = block r d (face (d+1) r k) := by
  rw [face_eq]
  simp [rails,part,duo,TRIO.shiftr01,block,tags,Nat.add_comm,show 1+(r+1) = r+2 by omega];omega

theorem rows_next (d r k n : Nat) :
    rows d r k (n+1) = block r d (face (d+1) r k) ++ rows (d+1) (r+1) k n := by
  rw [rows,repeat_next,part_rails];rfl

theorem rows_end (d r k n : Nat) :
    rows d r k (n+1) = rows d r k n ++ block (r+n) (d+n) (face (d+n+1) (r+n) k) := by
  rw [rows,repeatPart,List.range_succ,List.flatMap_append,List.flatMap_singleton,
    show r+1+n = r+n+1 by omega,part_rails];rfl

theorem expand_face (A : Mat) (d r k n : Nat) :
    expand (A ++ block r d (face (d+1) r (k+1))) n = A ++ rows d r k n := by
  have h := expand_part A d (r+1) n (rails k) (rails_ok _)
  rw [part_rails] at h
  rw [face_next];exact h

def lastRun (d r k n : Nat) (R : Mat) := rows d r k n ++ block (r+n) (d+n) R

theorem lastRun_next (d r k n : Nat) (R : Mat) :
    lastRun d r k (n+1) R = block r d (face (d+1) r k) ++ lastRun (d+1) (r+1) k n R := by
  rw [lastRun,rows_next,List.append_assoc,lastRun,show d+(n+1) = d+1+n by omega,
    show r+(n+1) = r+1+n by omega]

theorem between_face (A : Mat) (d r k n : Nat) :
    Between (A ++ block r d (face (d+1) r (k+1))) (A ++ lastRun d r k (n+1) []) n := by
  refine ⟨block (r+(n+1)) (d+(n+1)) [],face (d+(n+1)+1) (r+(n+1)) k,?_,?_⟩
  · rw [expand_face,List.append_assoc];rfl
  rw [expand_face,rows_end,lastRun]
  simp [block]

theorem snow_order (k : Nat) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight (cargo k)) (Levels.node r y)) = true := by
  apply isOT_app_of (snow_ot k) ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem snow_shelf_ot (ha : isOT (psi a (weight (cargo k)) z) = true)
    (hle : S = [] ∨ S = cargo k) :
    isOT (psi a (shelf (cargo k) r S) z) = true := by
  have hs : isOT (node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact snow_node _ _
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,snow_order k r hs,rfl,z_le _,?_⟩
  intro q hq
  rw [shelf,comps_app] at hq
  refine lt_of_le_of_lt ?_ (shelf_gt (cargo k) r S)
  rcases List.mem_append.mp hq with hv|hv
  · exact (comps_lt ha _ hv).le
  rw [Levels.node,comps] at hv
  simp only [List.mem_append,comps,List.not_mem_nil,or_false] at hv
  split at hv
  · contradiction
  simp only [List.mem_cons,List.mem_append] at hv
  rcases hv with rfl|hh|hh
  · rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  · rcases hle with rfl|rfl
    · contradiction
    exact (comps_lt ha _ hh).le
  rw [comps_natT _ _ (comps_mono (z_le _) hh)];exact z_le _

theorem snow_link (ha : isOT (psi a (weight (cargo k)) z) = true)
    (hle : S = [] ∨ S = cargo k) :
    Link a (weight (cargo k)) (weight (cargo k)) r (weight S) ∧ feed a (weight (cargo k)) r (weight S) = shelf (cargo k) r S := by
  have hl : weight S ≤ weight (cargo k) := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : isOT (node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact snow_node _ _
  have ho := hs
  have ht := snow_order k r ho
  have he : feed a (weight (cargo k)) r (weight S) = shelf (cargo k) r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact snow_shelf_ot ha hle,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem snow_erase (ha : isOT (psi a (weight (cargo k)) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = cargo k) :
    Link a (weight (cargo k)) (weight (cargo k)) r (shelf (cargo k) s S) ∧ feed a (weight (cargo k)) r (shelf (cargo k) s S) = shelf (cargo k) s S := by
  have hh := snow_shelf_ot (r := s) (a := idx r) (snow_node r k) hle
  have he : feed a z r (shelf (cargo k) s S) = shelf (cargo k) s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt (cargo k) s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf (cargo k) s S) z) (psi (idx r) (shelf (cargo k) s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := snow_shelf_ot (r := s) ha hle
  have hf : Frame a (weight (cargo k)) z r (shelf (cargo k) s S) := ⟨hh,he.symm ▸ hv,snow_order k r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt (cargo k) s S)).trans he⟩
  have hp := snow_mass k
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩


theorem snow_climb (ha : isOT (psi a (snow k) z) = true) (hl : a < idx r)
    (hp : Run g a d A (snow k) (snow k)) (hle : S = [] ∨ S = cargo k) (n : Nat)
    (h : Run g (idx (r+n)) (d+n+1) L (weight S) (weight S)) :
    ∃ x, Run g a d (A ++ lastRun d r k n L) x (shelf (cargo k) (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := snow_link (r := r) ha hle
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach h (.inl hf)⟩
  | succ n ih =>
    rw [show r+n.succ = r+1+n by omega,show d+n.succ = d+1+n by omega] at h
    obtain ⟨_,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (snow_node r k)
      (Strip.mono (by omega)) .ridgeCase h
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := snow_erase ha hl (show r < r+(n+1) by omega) hle
    rw [← he,lastRun_next]
    exact ⟨_,hp.attach hx (.inl hf)⟩

theorem snow_step (k : Nat) : snow (k+1) = app (snow k) Lift.W := by
  rw [snow_eq,snow_eq,bare_weight,bare_weight,Mountain.pile,mulT_succ',app_assoc]

theorem face_piece (g : T) (k d r n : Nat) :
    Piece g r d (lastRun d r k (n+1) []) (fs (snow (k+1)) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := snow_climb (a := idx r) (r := r+1) (d := d+1) (g := g)
    (snow_node r k) (Strip.mono (by omega)) .ridgeCase (.inl rfl) n .nil
  rw [lastRun_next,snow_step,fs_app _ (by decide),Mountain.fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,snow_shelf_ot (r := r+1+n) (snow_node r k) (.inl rfl)⟩

theorem face_wall (hp : Run g a d L x b) (hf : Edge a x b r (snow k)) :
    Wall g a d (L ++ block r d (face (d+1) r k)) (feed a b r (snow k)) := by
  cases k with
  | zero => exact crest_wall hp hf
  | succ k =>
    have hc : cof (snow (k+1)) = .omega := by rw [snow_step,cof_app _ (by decide)];rfl
    have hc' : cof (feed a b r (snow (k+1))) = .omega := by
      rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
      · rw [feed,he,cof_app _ (by simp)]
        exact (omega_psi _ hc 0).1
      rw [feed,he];exact hc
    refine ⟨hc',Nested.increasing hc',?_⟩
    intro n
    let j := r+n+2
    have hj : n+1 < j := by unfold j;omega
    obtain ⟨R,w,hq,hu,ho⟩ := face_piece g k d r n
    have hs : Aligned (idx r) (snow (k+1)) (fs (snow (k+1)) (natT j)) := by
      refine .inr ⟨mass_high (snow_mass _) r,?_⟩
      rw [snow_step,fs_app _ (by decide),Mountain.fs_W]
      refine ⟨fun h => (show Om (natT j) ≠ z by simp [Om]) (app_eq_z h).2,?_⟩
      intro q hq
      rw [summands_app] at hq
      rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
      rcases List.mem_append.mp hq with hq|hq
      · exact ((Normal.small_node (r+1) z).trans_le (weight_mem hq)).asymm
      rw [List.mem_singleton.mp hq]
      exact (le_psi_sub (Strip.mono.monotone (show r+2 ≤ j by unfold j;omega))).not_gt
    obtain ⟨_,hf',he,ha⟩ := hf.aligned hc hs (by omega)
    refine ⟨j,L++lastRun d r k (n+1) [],hj,?_,by rw [he];exact ha,?_⟩
    · rw [he,hq]
      exact (hp.attach hu hf').body
    intro P;rw [← List.append_assoc,← List.append_assoc];exact between_face ..

#print axioms face_wall
end Ytosk.Inverse.Ramp

