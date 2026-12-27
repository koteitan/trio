import Inverse.FanActive

/-! # Moving along the copies of a row ending in an empty marker -/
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

open Nested (upper_mono app_lt)
open Mountain (Increasing Between upper_limit stable_upper shelf shelf_gt shelf_cut fs_W)
open March (unit rises rises_next rises_end)
variable {V : Cargo}

structure Wall (g a : T) (d : Nat) (M : Mat) (y : T) : Prop where
  limit : cof y = .omega
  inc : Increasing y
  move : ∀ n, ∃ j R, n+1 < j ∧ Body g a d R (fs y (natT j)) ∧ Aligned a y (fs y (natT j)) ∧
    ∀ P, Between (P ++ M) (P ++ R) n

theorem Wall.up (hp : Run g a d L x b) (h : Wall g (idx r) (d+1) R y)
    (hf : Edge a x b r y) : Wall g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, n+1 < j ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Aligned a (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, Between (P++(L ++ block r d R)) (P++Q) n := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.move n
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hc,hf',hh,hs'⟩ := hf.aligned h.limit hs (by omega)
      refine ⟨j+1,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
        by rw [hh];exact hs',?_⟩
      intro P
      have hv := he (P ++ L ++ [(d,r+1,0)])
      rw [List.append_assoc,List.append_assoc,List.singleton_append,List.append_assoc,List.append_assoc,List.singleton_append] at hv
      exact hv
  obtain ⟨_,_,_,hc,_⟩ := step 0
  refine ⟨hc,?_,?_⟩
  · rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he];exact h.inc.up h.limit p r
    rw [feed,he];exact h.inc
  intro n
  obtain ⟨j,Q,hj,_,hh⟩ := step n
  exact ⟨j,Q,hj,hh⟩


def load (m : Nat) (S : Cargo) := Mountain.repeated [] Lift.W m ++ S
theorem load_eq (m : Nat) (S : Cargo) : weight (load m S) = cost m S := by
  rw [load,Mountain.weight_app,Mountain.repeated_weight];rfl

structure Band (g : T) (m r : Nat) (U V : Cargo) : Prop where
  run : ∀ d i, r ≤ i → Run g (idx i) d (train d (i+1) m V) (weight U) (weight U)
  node : ∀ i, r ≤ i → isOT (Levels.node i (weight U)) = true
  exp : ∀ A d n, expand (A ++ unit d (r+1) m V ++ [(d+1,r+2,1)]) n = A ++ rises d (r+1) m V n

theorem Bundle.band (h : Bundle g m r S) (hn : allowed m S) : Band g m r (load m S) S := by
  refine ⟨?_,?_,fun A d n => expand_rises A d n h⟩
  · intro d i hi;rw [load_eq];exact (h.raise hi).run hn
  intro i hi;rw [load_eq];exact (h.raise hi).toPacket.node

theorem snow_band (g : T) (r m n : Nat) :
    Band g (m+1) r (load (m+1) (Mountain.bare n)) (Mountain.bare (n+1)) := by
  refine ⟨?_,?_,fun A d k => March.expand_rises A d _ _ k (Mountain.bare_bundle _).sound⟩
  · intro d i hi;rw [load_eq,← face_train];exact .ridgeCase
  intro i hi;rw [load_eq];exact snow_node _ _ _

theorem Band.ot (h : Band g m r U V) : isOT (weight U) = true := isOT_arg (h.node r le_rfl)

def path (d r m : Nat) (U : Cargo) (n : Nat) (Q : Mat) :=
  rises d (r+1) m U n ++ block (r+n) (d+n) Q

theorem path_next (d r m : Nat) (U : Cargo) (n : Nat) (Q : Mat) :
    path d r m U (n+1) Q = block r d (train (d+1) (r+1) m U) ++ path (d+1) (r+1) m U n Q := by
  rw [path,rises_next,List.append_assoc,path,show d+(n+1) = d+1+n by omega,
    show r+(n+1) = r+1+n by omega];rfl

theorem Band.between (h : Band g m r U V) (A : Mat) (d n : Nat) :
    Between (A ++ unit d (r+1) m V ++ [(d+1,r+2,1)]) (A ++ path d r m V (n+1) []) n := by
  refine ⟨block (r+(n+1)) (d+(n+1)) [],train (d+(n+1)+1) (r+(n+1)+1) m V,?_,?_⟩
  · rw [h.exp,List.append_assoc];rfl
  rw [h.exp,rises_end,path,show r+1+(n+1) = r+(n+1)+1 by omega]
  simp only [List.append_assoc]
  rfl

theorem Band.order (hb : Band g m i U V) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight U) (Levels.node r y)) = true := by
  apply isOT_app_of hb.ot ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem Band.shelf_ot (h : Band g m i U V) (hi : i ≤ r) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) :
    isOT (psi a (shelf U r S) z) = true := by
  have hs : isOT (Levels.node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact h.node _ hi
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order r hs,rfl,z_le _,?_⟩
  intro q hq
  rw [shelf,comps_app] at hq
  refine lt_of_le_of_lt ?_ (shelf_gt U r S)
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

theorem Band.link (h : Band g m i U V) (hi : i ≤ r) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) :
    Link a (weight U) (weight U) r (weight S) ∧ feed a (weight U) r (weight S) = shelf U r S := by
  have hl : weight S ≤ weight U := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : isOT (Levels.node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact h.node _ hi
  have ho := hs
  have ht := h.order r ho
  have he : feed a (weight U) r (weight S) = shelf U r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact h.shelf_ot hi ha hle,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem Band.erase (h : Band g m i U V) (hi : i ≤ r) (ha : isOT (psi a (weight U) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = U) :
    Link a (weight U) (weight U) r (shelf U s S) ∧ feed a (weight U) r (shelf U s S) = shelf U s S := by
  have hh := h.shelf_ot (hi.trans hr.le) (a := idx r) (h.node _ hi) hle
  have he : feed a z r (shelf U s S) = shelf U s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt U s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf U s S) z) (psi (idx r) (shelf U s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := h.shelf_ot (hi.trans hr.le) ha hle
  have hf : Frame a (weight U) z r (shelf U s S) := ⟨hh,he.symm ▸ hv,h.order r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt U s S)).trans he⟩
  by_cases hn : U = []
  · subst U;exact ⟨fun _ _ => Normal.small_node _ _,.inl hf⟩
  have hp : Mass (weight U) := by
    refine ⟨h.ot,?_,fun _ hq => weight_mem hq⟩
    cases U with
    | nil => contradiction
    | cons => rw [weight];exact (Mountain.upper_ge _).trans (le_app_self _ _)
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩

theorem Band.climb (h : Band g m i U V) (hi : i ≤ r) (ha : isOT (psi a (weight U) z) = true) (hl : a < idx r)
    (hp : Run g a d A (weight U) (weight U)) (hle : S = [] ∨ S = U) (n : Nat)
    (ht : Run g (idx (r+n)) (d+n+1) L (weight S) (weight S)) :
    ∃ x, Run g a d (A ++ path d r m V n L) x (shelf U (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.link (r := r) hi ha hle
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach ht (.inl hf)⟩
  | succ n ih =>
    rw [show r+n.succ = r+1+n by omega,show d+n.succ = d+1+n by omega] at ht
    obtain ⟨_,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (hi.trans (Nat.le_succ _)) (h.node r hi)
      (Strip.mono (by omega)) (h.run _ _ hi) ht
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase hi ha hl (show r < r+(n+1) by omega) hle
    rw [← he,path_next]
    exact ⟨_,hp.attach hx (.inl hf)⟩

theorem Band.piece (h : Band g m r U V) (d n : Nat) :
    Piece g r d (path d r m V (n+1) []) (fs (app (weight U) Lift.W) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := h.climb (Nat.le_succ _) (a := idx r) (r := r+1) (d := d+1) (g := g)
    (h.node r le_rfl) (Strip.mono (by omega)) (h.run _ _ le_rfl) (.inl rfl) n .nil
  rw [path_next,fs_app _ (by decide),Mountain.fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,h.shelf_ot (r := r+1+n) (by omega) (h.node r le_rfl) (.inl rfl)⟩

theorem Band.wall (h : Band g m r U V) (hp : Run g a d L x b)
    (hf : Edge a x b r (app (weight U) Lift.W)) :
    Wall g a d (L ++ (unit d (r+1) m V ++ [(d+1,r+2,1)])) (feed a b r (app (weight U) Lift.W)) := by
  have hmass : Mass (app (weight U) Lift.W) := by
    have he : app (weight U) Lift.W = weight (U++[([],z)]) := (Mountain.weight_snoc ..).symm
    refine ⟨isOT_arg hf.child,?_,?_⟩
    · rw [← add_eq_app (isOT_arg hf.child)]
      exact add_le_add_right _ h.ot (by decide) (z_le _)
    rw [he];exact fun _ hq => weight_mem hq
  have hc : cof (app (weight U) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have hc' : cof (feed a b r (app (weight U) Lift.W)) = .omega := by
    rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he,cof_app _ (by simp)]
      exact (omega_psi _ hc 0).1
    rw [feed,he];exact hc
  refine ⟨hc',Nested.increasing hc',?_⟩
  intro n
  let j := r+n+2
  have hj : n+1 < j := by unfold j;omega
  obtain ⟨R,w,hq,hu,ho⟩ := h.piece d n
  have hs : Aligned (idx r) (app (weight U) Lift.W) (fs (app (weight U) Lift.W) (natT j)) := by
    refine .inr ⟨mass_high hmass r,?_⟩
    rw [fs_app _ (by decide),Mountain.fs_W]
    refine ⟨fun h => (show Om (natT j) ≠ z by simp [Om]) (app_eq_z h).2,?_⟩
    intro q hq
    rw [summands_app] at hq
    rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    rcases List.mem_append.mp hq with hq|hq
    · exact ((Normal.small_node (r+1) z).trans_le (weight_mem hq)).asymm
    rw [List.mem_singleton.mp hq]
    exact (le_psi_sub (Strip.mono.monotone (show r+2 ≤ j by unfold j;omega))).not_gt
  obtain ⟨_,hf',he,ha⟩ := hf.aligned hc hs (by omega)
  refine ⟨j,L++path d r m V (n+1) [],hj,?_,by rw [he];exact ha,?_⟩
  · rw [he,hq]
    exact (hp.attach hu hf').body
  intro P;rw [← List.append_assoc,← List.append_assoc];rw [← List.append_assoc];exact h.between ..



theorem Bundle.wall (h : Bundle g m r S) (hn : allowed m S) (hp : Run g a d L x b)
    (hf : Edge a x b r (app (cost m S) Lift.W)) :
    Wall g a d (L ++ block r d (train (d+1) (r+1) m S ++ [(d+1,r+2,1)]))
      (feed a b r (app (cost m S) Lift.W)) := by
  rw [← load_eq] at hf ⊢
  simpa [unit,train,block] using (h.band hn).wall hp hf

theorem snow_step (m k : Nat) : snow m (k+1) = app (snow m k) Lift.W := by
  rw [snow,snow,cost,cost,Mountain.bare_weight,Mountain.bare_weight,Mountain.pile,
    mulT_succ',carry,carry,app_assoc]

theorem face_next (d r m k : Nat) :
    face d r m (k+1) = face d r m k ++ [(d,r+2,1)] := by
  rw [face_train,face_train,train,train,Mountain.bare_row,Mountain.bare_row]
  simp [Mountain.tags,List.replicate_succ',List.append_assoc]

theorem snow_wall (hp : Run g a d L x b) (hf : Edge a x b r (snow m (k+1))) :
    Wall g a d (L ++ block r d (face (d+1) r m (k+1))) (feed a b r (snow m (k+1))) := by
  rw [snow_step,snow,← load_eq] at hf ⊢
  rw [face_next,face_train]
  simpa [unit,train,block] using (snow_band g r m k).wall hp hf

def enclose (s d m : Nat) (S : Cargo) (M : Mat) :=
  train (d+1) (s+1) m S ++ (d+1,s+2,1)::M

theorem through (P : Mat) (d s m : Nat) (S : Cargo) (M : Mat) :
    P ++ enclose s d m S M = (P ++ enclose s d m S []) ++ M := by simp [enclose]

open Deep (upper_step)
theorem Bundle.enclose (h : Bundle g m s S) (hm : Body g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) (hn : y ≠ z) :
    Body g (idx s) (d+1) (Fan.enclose s d m S M) (app (cost m S) (upper y)) :=
  (h.attach hm hl ho (.inr hn)).body

theorem pos (hc : cof y = .omega) (hj : 0 < j) : fs y (natT j) ≠ z := by
  cases j with
  | zero => contradiction
  | succ j => exact Normal.omega_pos hc j

theorem Wall.tag (hs : Bundle g m s S) (h : Wall g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Wall g (idx s) (d+1) (enclose s d m S M) (app (cost m S) (upper y)) := by
  have hh := upper_limit (cost m S) h.limit
  refine ⟨hh.1,?_,?_⟩
  · intro i j hij
    dsimp only
    rw [hh.2,hh.2]
    exact (app_lt_app_left_iff _).mpr (upper_mono (h.inc hij))
  intro n
  obtain ⟨j,R,hj,hr,_,he⟩ := h.move n
  refine ⟨j,enclose s d m S R,hj,?_⟩
  rw [hh.2]
  obtain ⟨ht,hu⟩ := upper_step h.limit ho j
  refine ⟨hs.enclose hr ((omega_ot (isOT_arg (isOT_app_right ho)) h.limit j).2.trans hl) ht (pos h.limit (by omega)),.inl hu,?_⟩
  intro P
  rw [through P d s m S M,through P d s m S R]
  exact he _

#print axioms Bundle.wall
#print axioms Wall.tag
end Ytosk.Inverse.Fan
