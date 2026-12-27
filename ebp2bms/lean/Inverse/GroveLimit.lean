import Inverse.GrovePath



/-! # Moving along the copies of a row ending in an empty marker -/
namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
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
    ∃ m, n ≤ m ∧ ∀ P, Between (P ++ M) (P ++ R) m

theorem Wall.up (hp : Run g a d L x b) (h : Wall g (idx r) (d+1) R y)
    (hf : Edge a x b r y) : Wall g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, n+1 < j ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Aligned a (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∃ m, n ≤ m ∧ ∀ P, Between (P++(L ++ block r d R)) (P++Q) m := by
    obtain ⟨j,Q,hj,hq,hs,m,hm,he⟩ := h.move n
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hc,hf',hh,hs'⟩ := hf.aligned h.limit hs (by omega)
      refine ⟨j+1,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
        by rw [hh];exact hs',m,hm,?_⟩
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


theorem Limit.wall {F : Nat → Mat} {J : Nat → Nat} {Q : Nat → Nat → Mat}
    (h : Limit r F y J Q) (ht : ∀ i n, Body g (idx r) (i+1) (Q i n) (fs y (natT (J n))))
    (hp : Run g a d L x b) (hf : Edge a x b r y) :
    Wall g a d (L ++ block r d (F (d+1))) (feed a b r y) := by
  have hc : Ytosk.cof (feed a b r y) = .omega := by
    rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he,cof_app _ (by simp)]
      exact (omega_psi _ h.cof 0).1
    rw [feed,he];exact h.cof
  refine ⟨hc,Nested.increasing hc,?_⟩
  intro n
  obtain ⟨hj,ha,hm⟩ := h.next n
  have hot := ht d n
  generalize J n = j at hj ha hot
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨_,hf',he,ha'⟩ := hf.aligned h.cof ha (by omega)
    obtain ⟨m,hg,hb⟩ := hm d
    refine ⟨j+1,L ++ block r d (Q d n),hj,by rw [he];exact (hp.join hot hf').body,
      by rw [he];exact ha',m,hg,?_⟩
    intro P
    rw [← List.append_assoc,← List.append_assoc];exact hb _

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
  refine ⟨j,L++path d r m V (n+1) [],hj,?_,by rw [he];exact ha,n,le_rfl,?_⟩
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
    Body g (idx s) (d+1) (Grove.enclose s d m S M) (app (cost m S) (upper y)) :=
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
  obtain ⟨j,R,hj,hr,_,l,hl',he⟩ := h.move n
  refine ⟨j,enclose s d m S R,hj,?_⟩
  rw [hh.2]
  obtain ⟨ht,hu⟩ := upper_step h.limit ho j
  refine ⟨hs.enclose hr ((omega_ot (isOT_arg (isOT_app_right ho)) h.limit j).2.trans hl) ht (pos h.limit (by omega)),.inl hu,l,hl',?_⟩
  intro P
  rw [through P d s m S M,through P d s m S R]
  exact he _

#print axioms Bundle.wall
#print axioms Wall.tag
end Ytosk.Inverse.Grove



/-! # Expanding the first empty marker after any number of pairs -/
namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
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
  refine ⟨r+n+2,L++March.rises d (r+1) (m+1) [] (n+1),by omega,?_,by rw [he];exact ha,n,le_rfl,?_⟩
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
end Ytosk.Inverse.Grove



namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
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
open Deep (nat_lt)


open Deep (upper_step)
open Mountain (upper_limit stable_upper repeated repeated_weight repeated_row upper_succ upper_fs repeat_tag)
open Normal (omega_pos stable_ground state state_succ)

structure Changing (g : T) (a : T) (d : Nat) (A : Mat) (e : Nat) (x y : T) : Prop where
  pos : 0 < e
  limit : Ytosk.cof y = .omega
  stable : ∀ n, Stable y (fs y (natT (n+2)))
  move : ∀ n {N : Mat}, Tree N (fs x (natT (n+2))) →
    Body g a d (A ++ liftBy e N) (fs y (natT (n+2)))

theorem Run.change (h : Run g a d L w b) (hd : 0 < d) (ht : Tree M x) (hc : cof x = .omega)
    (ho : isOT (app w x) = true) : Changing g a d L d x (app b x) := by
  have hn : x ≠ z := by intro he; rw [he] at hc; contradiction
  have hl := val_lt_Om1 (Tower.val ht)
  refine ⟨hd,by rw [cof_app _ hn,hc],?_,?_⟩
  · intro n
    rw [fs_app _ hn]
    exact stable_ground b hn (omega_pos hc (n+1)) hl ((omega_ot ht.data.2.2.ot hc _).2.trans hl)
  intro n N hg
  rw [fs_app _ hn]
  refine .mk h hg ?_
  rw [← fs_app _ hn]
  exact (omega_ot ho (by rw [cof_app _ hn,hc]) _).1

theorem Changing.up (hp : Run g a d L w b) (h : Changing g (idx r) (d+1) A e x y)
    (hf : Edge a w b r y) : Changing g a d (L ++ block r d A) e x (feed a b r y) := by
  have hh (n : Nat) := hf.omega h.limit (h.stable n) (by omega)
  refine ⟨h.pos,(hh 0).1,?_,?_⟩
  · intro n; rw [(hh n).2.2.1]; exact (hh n).2.2.2
  intro n N hg
  rw [(hh n).2.2.1,List.append_assoc,block,List.cons_append]
  exact (hp.join (h.move n hg) (hh n).2.1).body

theorem Run.repeat (hp : Run g a d L x b) (h : Body g (idx r) (d+1) R y)
    (hf : Edge a x b r (app y one)) (n : Nat) :
    Run g a d (L ++ many (block r d R) n) (app x (mulT (node r y) n)) (state a b r y n) := by
  induction n with
  | zero => simpa [many,mulT,state]
  | succ n ih =>
    have he : many (block r d R) (n+1) = many (block r d R) n ++ block r d R := by
      simp [many,List.range_succ]
    rw [he,← List.append_assoc,mulT_succ',← app_assoc,state_succ]
    exact ih.join h (hf.each n)

/-- The bottom successor duplicates the entire last positive-index node. -/
def Tip (g : T) (r d : Nat) (R : Mat) (y : T) : Prop :=
  ∃ L v, y = app v one ∧ Body g (idx r) (d+1) L v ∧
    ∀ P n, expand (P ++ block r d R) n = P ++ many (block r d L) n

theorem Run.tip (h : Run g (idx r) (d+1) R w u) (ht : Tree M x)
    (ho : isOT (app w x) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) :
    Tip g r d (R ++ Groups.liftBy (d+1) M) (app u x) := by
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc] at ho ⊢
  refine ⟨_,_,rfl,Body.mk h (ht.child hm 1).1 (isOT_app_left ho),?_⟩
  intro P n
  have hh := h.read.1 (ground (ht.child hm 1).1 _) (isOT_app_left ho)
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  rw [many,block,block,← Badge.repeat_at (r := r) P hh.floor]
  conv_lhs => rw [he]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

def Repeating (g : T) (a : T) (d : Nat) (M : Mat) (y : T) : Prop :=
  SuccPath y ∧ ∀ n, ∃ j R, (j = n+2 ∨ j = n+3) ∧
    Body g a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, expand (P++M) (n+3) = P++R

theorem Tip.up (hp : Run g a d L x b) (h : Tip g r d R y) (hf : Edge a x b r y) :
    Repeating g a d (L ++ block r d R) (feed a b r y) := by
  obtain ⟨Q,v,rfl,hv,he⟩ := h
  refine ⟨SuccPath.step hf.child (.base (fun he => (show one ≠ z by decide) (app_eq_z he).2) (isSucc_succ _)),?_⟩
  intro n
  obtain ⟨j,hj,hh,hs⟩ := hf.state_stable (n+1)
  refine ⟨j,L++many (block r d Q) (n+3),hj,?_,by rw [hh];exact hs,?_⟩
  · rw [hh];exact (hp.repeat hv hf _).body
  intro P;rw [← List.append_assoc,he,List.append_assoc]

theorem Repeating.up (hp : Run g a d L x b) (h : Repeating g (idx r) (d+1) R y)
    (hf : Edge a x b r y) : Repeating g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, (j = n+2 ∨ j = n+3) ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, expand (P++(L ++ block r d R)) (n+3) = P++Q := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.2 n
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.1.cof hs (by omega)
    refine ⟨j+1,L++block r d Q,hj,hc,by rw [hh];exact (hp.join hq hf').body,
      by rw [hh];exact hs',?_⟩
    intro P
    have hh := he (P ++ L ++ [(d,r+1,0)])
    rw [List.append_assoc,List.append_assoc,List.singleton_append,List.append_assoc,List.append_assoc,List.singleton_append] at hh
    exact hh
  refine ⟨SuccPath.step hf.child (.arg h.1.ne_z' h.1.not_succ h.1),?_⟩
  intro n
  obtain ⟨j,Q,hj,_,hh⟩ := step n
  exact ⟨j,Q,hj,hh⟩


theorem Changing.tag (hs : Bundle g m s S) (h : Changing g wT (d+2) A e x y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Changing g (idx s) (d+1) (enclose s d m S A) e x (app (cost m S) (upper y)) := by
  have hh := upper_limit (cost m S) h.limit
  refine ⟨h.pos,hh.1,?_,?_⟩
  · intro n
    rw [hh.2];exact (upper_step h.limit ho _).2
  intro n N hg
  rw [hh.2,enclose,List.append_assoc,List.cons_append]
  exact hs.enclose (h.move n hg) ((omega_ot (isOT_arg (isOT_app_right ho)) h.limit (n+2)).2.trans hl) (upper_step h.limit ho _).1 (omega_pos h.limit _)

theorem Repeating.tag (hs : Bundle g m s S) (h : Repeating g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Repeating g (idx s) (d+1) (enclose s d m S M) (app (cost m S) (upper y)) := by
  have hh := upper_limit (cost m S) h.1.cof
  refine ⟨SuccPath.append _ (.arg h.1.ne_z' h.1.not_succ h.1),?_⟩
  intro n
  obtain ⟨j,R,hj,hr,_,he⟩ := h.2 n
  refine ⟨j,enclose s d m S R,hj,?_⟩
  rw [hh.2]
  obtain ⟨ht,hu⟩ := upper_step h.1.cof ho j
  refine ⟨hs.enclose hr ((omega_ot (isOT_arg (isOT_app_right ho)) h.1.cof j).2.trans hl) ht (Grove.pos h.1.cof (by omega)),hu,?_⟩
  intro P
  rw [through P d s m S M,through P d s m S R]
  exact he _

theorem Bundle.repeat (h : Bundle g m r S) (ht : Body g wT (d+1) M x) (hl : x < bound m r) (n : Nat) (hn : 0 < n)
    (ho : isOT (app (cost m S) (mulT (upper x) n)) = true) (hh : allowed m S ∨ x ≠ z) :
    Body g (idx r) d (train d (r+1) m S ++ many ((d,r+2,1)::M) n)
      (app (cost m S) (mulT (upper x) n)) := by
  have hb : Bundle g m r (S++repeated (shift (d+1) 0 M) x n) := by
    refine bundle ?_ ?_ (by rw [cost_app,repeated_weight];exact ho) ?_
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact h.carry _ hp
      obtain rfl := (List.mem_replicate.mp hp).2
      exact ht.move 0
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact h.small _ hp
      obtain rfl := (List.mem_replicate.mp hp).2
      exact hl
    rcases h.first with he|hf
    · exact .inl he
    by_cases hm : m = 0
    · exact .inl hm
    right
    by_cases hs : S = []
    · subst S
      cases n with
      | zero => contradiction
      | succ n =>
        rintro u S he;cases he
        exact fun hz => hh.elim (fun h' => (h'.resolve_left hm) rfl)
          (fun h' => h' ((ht.move 0).sky_empty.mp hz))
    exact hf.extend hs
  have hr := (hb.run (r := r) (d := d) (.inr (by simp [repeated,hn.ne']))).body
  rw [cost_app,repeated_weight,train,Mountain.row_app,repeated_row,box,shift_back ht.floor,
    ← List.append_assoc] at hr
  exact hr

theorem extra (d r m n : Nat) :
    train d (r+1) (m+1) [] ++ many [(d,r+2,1)] (n+1) = face d r m n := by
  have he : box d (r+1) [] = [(d,r+2,1)] := by simp [box,lift_nil]
  rw [← he,← repeated_row _ _ _ z,show repeated [] z (n+1) = Mountain.bare (n+1) from rfl,
    face_train,train,train,show row d (r+1) [] = [] from rfl,List.append_nil]

theorem box_repeat (h : Bundle g m s S) (hp : Run g wT (d+2) L x b) (ht : Tree M y)
    (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (hv : isOT (app x y) = true)
    (hl : app b y < bound m s) (ho : isOT (app (cost m S) (upper (app b y))) = true) :
    Repeating g (idx s) (d+1) (enclose s d m S (L ++ liftBy (d+2) M)) (app (cost m S) (upper (app b y))) := by
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc] at hv ho hl ⊢
  have hh := upper_succ (cost m S) (app b (evaluate (expand M 1)))
  have hg := Body.mk hp (ht.child hm 1).1 (isOT_app_left hv)
  refine ⟨hh,?_⟩
  intro n
  have hx := (omega_ot ho hh.cof (n+3)).1
  rw [upper_fs] at hx
  have hs (j : Nat) : Stable (app (cost m S) (upper (app (app b (evaluate (expand M 1))) one)))
      (fs (app (cost m S) (upper (app (app b (evaluate (expand M 1))) one))) (natT (j+1))) := by
    rw [upper_fs]
    apply stable_upper _ _ _ ho
    · simp [mulT,upper]
    intro q hq;exact ⟨_,summands_mulT ⟨_,_,rfl⟩ _ _ hq⟩
  let Q := train (d+1) (s+1) m S ++ many ((d+1,s+2,1)::(L ++ liftBy (d+2) (expand M 1))) (n+3)
  have he' (P : Mat) : expand (P ++ enclose s d m S (L ++ liftBy (d+2) M)) (n+3) = P ++ Q := by
    have hm' : M = expand M 1 ++ [(0,0,0)] := by
      have := List.length_pos_iff.mpr hm
      have hc : M[M.length-1] = (0,0,0) := by
        simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
      rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
    unfold Q
    rw [enclose,← List.append_assoc,← List.append_assoc,many,
      ← repeat_tag (r := s+1) _ hg.floor]
    conv_lhs => rw [hm']
    simp [lift_shift,TRIO.shiftr01,List.append_assoc]
  
  by_cases hn : allowed m S ∨ app b (evaluate (expand M 1)) ≠ z
  · refine ⟨n+3,Q,.inr rfl,?_,hs _,he'⟩
    rw [upper_fs];exact h.repeat hg ((le_app_self _ _).trans_lt hl) (n+3) (by omega) hx hn
  obtain ⟨ha,hz⟩ := not_or.mp hn
  obtain ⟨hm0,hS⟩ := not_or.mp ha
  obtain rfl := not_not.mp hS
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hv := hg.sky_empty.mpr (not_not.mp hz)
  refine ⟨n+2,Q,.inl rfl,?_,hs _,he'⟩
  unfold Q
  rw [hv,extra,upper_fs,not_not.mp hz,cost_nil]
  have hu := (Run.ridgeCase (g := g) (d := d+1) (r := s) (m := m) (k := n+2)).body
  rw [snow,cost,carry,Mountain.bare_weight] at hu
  exact hu

#print axioms Changing.tag
#print axioms Repeating.tag
#print axioms box_repeat
end Ytosk.Inverse.Grove



namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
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
open Deep (nat_lt)


inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | initial {F : Nat → Mat} {y : T} {J : Nat → Nat} {Q : Nat → Nat → Mat} :
      Limit s F y J Q → (∀ i n, Body g (idx s) (i+1) (Q i n) (fs y (natT (J n)))) →
      Ending g s d (F (d+1)) y
  | ridgeCase {m k : Nat} : Ending g s d (face (d+1) s m k) (snow m k)
  | tag {m : Nat} {S : Cargo} : Bundle g m s S → allowed m S → Ending g s d (train (d+1) (s+1) m S ++ [(d+1,s+2,1)]) (app (cost m S) Lift.W)
  | wall {M : Mat} {y : T} : Wall g (idx s) (d+1) M y → Ending g s d M y
  | empty : Ending g s d [] z
  | branch {k e : Nat} {A : Mat} {y : T} : Branch g k (idx s) (d+1) A e y → k < s+1 →
      Ending g s d (A ++ [(e,k+1,0)]) y
  | active {M : Mat} {y : T} : Active g s d (block s d M) y → Ending g s d M y
  | changing {A M : Mat} {e : Nat} {x y : T} : Changing g (idx s) (d+1) A e x y → Tree M x → M ≠ [] →
      col M (M.length-1) ≠ (0,0,0) → Ending g s d (A ++ liftBy e M) y
  | tip {M : Mat} {y : T} : Tip g s d M y → Ending g s d M y
  | repeating {M : Mat} {y : T} : Repeating g (idx s) (d+1) M y → Ending g s d M y

theorem Branch.ending (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) :
    Ending g s d (A ++ [(e,k+1,0)]) y := by
  rcases (h.level hs).eq_or_lt with rfl|hh
  · exact .active h.active
  exact .branch h hh


theorem Branch.tag_ending (hs : Bundle g m s S) (h : Branch g k wT (d+2) A e y)
    (hk : k ≤ s) (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Ending g s d (enclose s d m S (A++[(e,k+1,0)])) (app (cost m S) (upper y)) := by
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .branch (.tag hs h hk hl ho) (by omega)

theorem Ending.tag_up (hs : Bundle g m s S) (hp : Run g wT (d+2) L x b)
    (hh : Ending g r (d+2) M y) (hf : Edge wT x b r y)
    (hr : r ≤ s) (hl : feed wT b r y < bound m s) (ho : isOT (app (cost m S) (upper (feed wT b r y))) = true) :
    Ending g s d (enclose s d m S (L ++ block r (d+2) M)) (app (cost m S) (upper (feed wT b r y))) := by
  cases hh with
  | initial h ht => exact .wall ((h.wall ht hp hf).tag hs hl ho)
  | ridgeCase => exact .wall ((face_wall hp hf).tag hs hl ho)
  | tag ht hn => exact .wall ((ht.wall hn hp hf).tag hs hl ho)
  | wall hh => exact .wall ((hh.up hp hf).tag hs hl ho)
  | empty =>
    rw [hf.leaf] at hl ho ⊢
    exact (Branch.leaf hp hf).tag_ending hs (by omega) hl ho
  | @branch k e A y hb hk =>
    have h' := Branch.up hp hb (Strip.mono hk) hf
    rw [block,← List.cons_append,← List.append_assoc]
    exact h'.tag_ending hs (by omega) hl ho
  | active ha => exact .active (ha.tag hs hp hf hl ho)
  | changing hc ht hm hz =>
    rw [block,← List.cons_append,← List.append_assoc,enclose,← List.cons_append,← List.append_assoc]
    exact .changing ((hc.up hp hf).tag hs hl ho) ht hm hz
  | tip htip => exact .repeating ((htip.up hp hf).tag hs hl ho)
  | repeating he => exact .repeating ((he.up hp hf).tag hs hl ho)

def Below (g : T) (n : Nat) : Prop :=
  ∀ {M : Mat}, M.length < n → ∀ {P d s y}, Body g (idx s) (d+1) M y →
    standard (P ++ block s d M) → Ending g s d M y

theorem enclosed (hs : Bundle g m s S) (h : Body g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true)
    (hst : standard (P ++ block s d (enclose s d m S M)))
    (hn : allowed m S ∨ M ≠ [])
    (ih : Below g (enclose s d m S M).length) :
    Ending g s d (enclose s d m S M) (app (cost m S) (upper y)) := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  by_cases hm : N = []
  · subst N
    have he : v = z := by rw [← ht.eval];rfl
    rw [he,app_z_right] at ho hl ⊢
    rw [lift_nil,List.append_nil] at hst ih hn ⊢
    generalize heq : wT = a at hr
    cases hr with
    | nil | mobile | extra | ridgeCase | peak | mark => exact (idx_ne _ heq.symm).elim
    | root => contradiction
    | sky => exact .tag hs (hn.resolve_right (by simp))
    | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
      subst a
      have hcap : r ≤ s := by
        rw [sky_eq hf] at hl
        exact bound_le (pieces_lt hl (isOT_arg hf.parent |> fun ho => by rwa [sky_eq hf] at ho)).2
      let Q := R ++ liftBy (d+2+1) M
      have hn : standard ((P ++ block s d (enclose s d m S L)) ++ block r (d+2) Q) := by
        simpa [block,Q,enclose] using hst
      have hu := ih (M := Q) (by simp [Q,enclose];omega) (.mk hg ht hot) hn
      exact hu.tag_up hs hp hf hcap hl ho
  by_cases hz : col N (N.length-1) = (0,0,0)
  · exact .repeating (box_repeat hs hr ht hm hz hv hl ho)
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .changing ((hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 hv).tag hs hl ho) ht hm hz

theorem mark_ending (h : Bundle g m s S) (hn : allowed m S)
    (hst : standard (P ++ block s d (train (d+1) (s+1) m S)))
    (ih : Below g (train (d+1) (s+1) m S).length) :
    Ending g s d (train (d+1) (s+1) m S) (cost m S) := by
  induction S using List.reverseRecOn with
  | nil =>
    obtain rfl := hn.resolve_right (by simp)
    exact .empty
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    have ht : Body g wT 0 M x := h.carry _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ot
    rw [cost_more] at ho ⊢
    rw [train,Mountain.row_snoc,← List.append_assoc] at hst ih ⊢
    have hp : allowed m S ∨ liftBy (d+2) M ≠ [] := by
      by_cases ha : allowed m S
      · exact .inl ha
      obtain ⟨hm,hh⟩ := not_or.mp ha
      obtain rfl := not_not.mp hh
      refine .inr (List.length_pos_iff.mp ?_)
      rw [Groups.lift_length]
      exact List.length_pos_iff.mpr ((h.first.resolve_left hm) _ _ rfl)
    exact enclosed h.left (ht.lift _) (h.small _ (List.mem_append_right _ List.mem_cons_self)) ho hst hp ih

theorem Body.focus (h : Body g (idx s) (d+1) M y) (hs : standard (P ++ block s d M)) :
    Ending g s d M y := by
  induction M using (measure List.length).wf.induction generalizing P d s y with
  | h M ih =>
    obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,ho⟩ := h.unpack
    by_cases hm : N = []
    · subst N
      have hv : v = z := by rw [← ht.eval];rfl
      rw [hv,app_z_right,lift_nil,List.append_nil]
      rw [lift_nil,List.append_nil] at hs
      generalize he : idx s = a at hr
      cases hr with
      | sky => exact (idx_ne _ he).elim
      | root => simp [idx,natT] at he
      | @mobile r d' F E x y M ht hh =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        rw [ht.suffix]
        exact .changing ⟨by omega,ht.cof,ht.stable,hh d⟩ ht.tree ht.ne ht.last
      | @extra r d' F J x Q ht hh =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .initial ht hh
      | @ridgeCase r d' m k =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .ridgeCase
      | @peak r d' m =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        rw [March.chain_end]
        have hh := Branch.active (g := g) (d := d) (.peak (s := s) (m := m) rfl)
        rw [List.append_assoc,List.singleton_append] at hh
        exact .active hh
      | @mark r d' m S hb hn hc =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact mark_ending ⟨hb,hc⟩ hn hs (by
          intro M hm P d s y h hs
          apply ih _ _ h hs
          simp [lift_nil];exact hm)
      | nil => exact .empty
      | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
        subst a
        let Q := R ++ liftBy (d+1+1) M
        have hh : Body g (idx r) (d+1+1) Q (app u v) := .mk hg ht hot
        have hn : standard ((P ++ block s d L) ++ block r (d+1) Q) := by
          simpa [block,Q] using hs
        have hu := ih Q (by change Q.length < ((L ++ (d+1,r+1,0)::Q) ++ liftBy (d+1) []).length; simp; omega) hh hn
        change Ending g s d (L ++ block r (d+1) Q) (feed (idx s) b r (app u v))
        generalize hy : app u v = y' at hu hf ⊢
        clear hh hn
        unfold Q at hu ⊢
        generalize R ++ liftBy (d+1+1) M = Z at hu hs ⊢
        cases hu with
        | initial h ht => exact .wall (h.wall ht hp hf)
        | ridgeCase => exact .wall (face_wall hp hf)
        | tag ht hn => exact .wall (ht.wall hn hp hf)
        | wall hh => exact .wall (hh.up hp hf)
        | empty =>
          rw [hf.leaf]
          exact (Branch.leaf hp hf).ending hs
        | @branch k e A y' hb hk =>
          have h' := Branch.up hp hb (Strip.mono hk) hf
          rw [block,← List.cons_append,← List.append_assoc]
          apply h'.ending
          simpa [block,List.append_assoc] using hs
        | active ha => exact .active (ha.up hp hf)
        | changing hc ht hm hz =>
          rw [block,← List.cons_append,← List.append_assoc]
          exact .changing (hc.up hp hf) ht hm hz
        | tip htip => exact .repeating (htip.up hp hf)
        | repeating he => exact .repeating (he.up hp hf)
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact .tip (hr.tip ht ho hm hz)
    exact .changing (hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 ho) ht hm hz

#print axioms Body.focus
end Ytosk.Inverse.Grove



namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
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
open Deep (nat_lt)


open Scheme (Induct Solved solved_of_cover cap_solved)
open BMRank (rank)
open Relation Graft
open Mountain (Increasing Between)
variable {D E : trio.State}

open Nested (cap_tree increasing)

variable {H : Mat → T → Prop}
open Normal (omega_above)
open Fan (Moving moving_solved solved_seq)
theorem Active.solve (hp : Run g z 1 L x b) (h : Active g r 1 M y)
    (hf : Edge z x b r y) (hd : D.1 = P++L++M)
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z (feed z b r y) z) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hg',ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hg'
  obtain ⟨u',hl',hw⟩ := hf.next_diag hg' hl hy hns
  have hseed := hs.seed hl' (hw.ot_node hr.ot)
  have hn : D.1 ≠ [] := by obtain ⟨_,_,he,_⟩ := hg;rw [hd,he];simp
  have hv : feed z b r y ≠ z ∧ isSucc (feed z b r y) = false := by
    rcases step_cases (a := z) (b := b) hf.child with ⟨B,hB⟩|⟨he,_⟩
    · rw [feed,hB,isSucc_app _ (by simp)]
      exact ⟨fun h => (show psi (idx r) y z ≠ z by simp) (app_eq_z h).2,hg'.not_succ⟩
    rw [feed,he];exact ⟨hy,hns⟩
  apply solved_seq hn hr hw.cof_omega _ ih
  intro n
  obtain ⟨j,hj,R,hq,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal (fun hu ho => hs.seed hu ho) hg' hl ht j (by omega)
  have hlo := hw.fs_le_fsD (Interval.gam_lower hg'.node.2 (node k v) (Nat.le_of_succ_le (hj.trans hjl)))
  obtain ⟨ho,hhi⟩ := fsD_seed hseed hw hr.ot l
  have he' : fsD (psi z (feed z b r y) z) (gamS (idx k) t (node k v) l) =
      psi z (feed z b r (fsD y (Normal.index k t v j))) z := by
    rw [fsD_psi hv.1 hv.2];exact congrArg (fun t => psi z t z) hh
  rw [he'] at hlo ho hhi
  rw [hd,he,List.append_assoc]
  obtain ⟨Q,w,rfl,hu,_⟩ := hq
  exact ⟨_,⟨_,_,(hp.attach hu hf').body,rfl,rfl⟩,ho,hlo,hhi.1⟩

theorem Branch.solve (h : Branch g k z 1 A e y) (ha : Atomic P)
    (hd : D.1 = P++A++[(e,k+1,0)]) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  obtain ⟨rfl,hh⟩ := h.root_level ha (hd ▸ D.2)
  obtain ⟨_,v,hv,ho,hl,hb⟩ := h.drop rfl
  have hc : cof y = .big z := h.data.2.1
  have hseed := hl.soft.seed hr.ot hc le_rfl ho hb
  have hx : Rep P g (P++A) (psi z v z) := ⟨_,_,hv.body,rfl,rfl⟩
  obtain ⟨ht,ht'⟩ := cap_tree hd hh hc hr hseed hx (by
    intro i ht
    rw [gamS,List.append_assoc]
    exact ⟨_,_,h.fill_zero ht (by cases i <;>simp [gamS])
      (isOT_diag_seed hr.ot hc (lt_irrefl' _) hseed i),rfl,rfl⟩) ih
  exact cap_solved (by rw [hd];simp) ht ht'

theorem solve_seq (hd : D.1 = P++M) (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z))
    (hc : cof y = .omega) (hi : Increasing y)
    (hs : ∀ n, ∃ j R, n < j ∧ Body g z 1 R (fs y (natT j)) ∧
      expand (P++M) (n+3) = P++R)
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (psi z y z) := by
  have hx := (omega_psi z hc 0).1
  apply solved_seq hn hr hx _ ih
  intro n
  obtain ⟨j,R,hj,hq,he⟩ := hs n
  have ho := omega_ot hr.ot hx j
  rw [(omega_psi _ hc _).2] at ho
  rw [hd,he,(omega_psi _ hc _).2]
  exact ⟨_,⟨_,_,hq,rfl,rfl⟩,ho.1,(psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hi hj⟩)).le,ho.2⟩

theorem Wall.solve (h : Wall g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  have hc := (omega_psi z h.limit 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n+1 < j ∧ rank (trio.step D n) ≤ rank E ∧
      rank E < rank D ∧ Rep P g E.1 (psi z (fs y (natT j)) z) ∧ Tree E.1 (psi z (fs y (natT j)) z) := by
    obtain ⟨j,R,hj,hq,_,l,hle,he⟩ := h.move n
    obtain ⟨E,he',hl,hh⟩ := Between.state (R := P++R) (n := l) hn (by rw [hd];exact he P)
    have hl := (BMRank.le (expansion_reach D hle)).trans hl
    have hr' : Rep P g E.1 (psi z (fs y (natT j)) z) := ⟨_,_,hq,he',rfl⟩
    have ho := (omega_ot hr.ot hc j).1
    rw [(omega_psi z h.limit _).2] at ho
    exact ⟨E,j,hj,hl,hh,hr',ih E hh hr' ho⟩
  apply Scheme.solved_of_cover _ hn
  · intro n
    obtain ⟨E,j,hj,hl,hh,hg,ht⟩ := pick n
    exact ⟨E,hl,hh,_,hg,ht.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro n
    obtain ⟨E,j,_,hl,_,_,ht⟩ := pick n
    obtain ⟨B,k,hk,_,hh,_,hu⟩ := pick j
    have hv := (omega_ot hr.ot hc k).2
    rw [(omega_psi _ h.limit _).2] at hv
    exact ⟨B,hl.trans_lt ((Woods.tree_lt ht hu).mpr (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc (by omega : j < k)⟩))),hh,_,hu,hv⟩
  intro t ht hl
  obtain ⟨n,hg⟩ := Normal.omega_above hr.ot hc ht hl
  obtain ⟨E,j,hj,_,hh,_,hu⟩ := pick (n+1)
  rw [(omega_psi _ h.limit _).2] at hg
  exact ⟨E,hh,_,hu,hg.trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h.inc (by omega : n+1 < j)⟩))⟩

theorem Repeating.solve (h : Repeating g z 1 M y) (hd : D.1 = P++M)
    (hn : D.1 ≠ []) (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z y z) := by
  apply solve_seq hd hn hr h.1.cof (fun _ _ hh => h.1.fs_mono_nat' hh) _ ih
  intro n
  obtain ⟨j,R,hj,hq,_,he⟩ := h.2 n
  exact ⟨j,R,by omega,hq,he P⟩

theorem Changing.solve (h : Changing g z 1 A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hd : D.1 = P++(A++liftBy e M))
    (hr : Roots D.1 (psi z y z)) (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (psi z y z) := by
  rw [← List.append_assoc] at hd
  apply moving_solved _ ht hm hz hd hr ih
  refine ⟨h.pos,(omega_psi _ h.limit 0).1,?_⟩
  intro n N hg
  rw [List.append_assoc,(omega_psi _ h.limit _).2]
  exact ⟨_,_,h.move n hg,rfl,rfl⟩

theorem positive (ha : Atomic P) (hp : Run g z 1 L x b) (hg : Body g (idx r) 2 M y)
    (hf : Edge z x b r y) (hd : D.1 = P ++ (L ++ block r 1 M))
    (hr : Roots D.1 (psi z (feed z b r y) z)) (ih : Induct (Rep P g) D) :
    Solved P (Rep P g) D (psi z (feed z b r y) z) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  have hs : standard (P ++ L ++ block r 1 M) := by rw [List.append_assoc,← hd];exact D.2
  cases hg.focus hs with
  | empty =>
    rw [hf.leaf] at hr ⊢
    exact (Branch.leaf hp hf).solve ha (by simpa [block] using hd) hr ih
  | branch hb hk =>
    exact (Branch.up hp hb (Strip.mono hk) hf).solve ha (by simpa [block] using hd) hr ih
  | active hv => exact hv.solve hp hf (by rw [List.append_assoc];exact hd) hr ih
  | initial h ht => exact (h.wall ht hp hf).solve hd hn hr ih
  | ridgeCase => exact (face_wall hp hf).solve hd hn hr ih
  | tag ht hne => exact (ht.wall hne hp hf).solve hd hn hr ih
  | wall hw => exact (hw.up hp hf).solve hd hn hr ih
  | changing hc ht hm hz =>
    exact (hc.up hp hf).solve ht hm hz (by simpa [block] using hd) hr ih
  | tip ht => exact (ht.up hp hf).solve hd hn hr ih
  | repeating hh => exact (hh.up hp hf).solve hd hn hr ih

theorem Run.succ (s : After.Base P g) (hf : Run g z 1 L w b)
    (ht : Tree M y) (hot : isOT (app w y) = true) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (hd : D.1 = P ++ L ++ liftBy 1 M) (hr : Roots D.1 (wrap b y))
    (ih : Induct (Rep P g) D) : Solved P (Rep P g) D (wrap b y) := by
  have ha := s.seed.atomic
  have hn : D.1 ≠ [] := by rw [hd];simp [ha.1]
  have hd' : D.1 = graft (P++L) M := hd
  have hi : SInvX (graft (P++L) M) := hd' ▸ (sInvX_std' D.2.1).resolve_left D.2.2
  have he := Graft.zero_step (hf.atomic ha) hi hm hz
  have hx := Groups.successor ht hm hz
  have hc : (trio.step D 1).1 = P ++ L ++ liftBy 1 (expand M 1) := by
    change expand D.1 _ = _
    rw [hd,Woods.single _ _ hm]
  have hh : D.1 = (trio.step D 1).1 ++ [(1,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have he : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    have he' : M = expand M 1 ++ [(0,0,0)] := by
      rw [expand_one,← he,List.take_append_getElem,show M.length-1+1 = M.length by omega,
        List.take_length]
    rw [hd,hc]
    conv_lhs => rw [he']
    simp [lift_shift,TRIO.shiftr01,List.append_assoc]
  let t := wrap b (evaluate (expand M 1))
  rw [hx,← app_assoc] at hot
  have hp : Rep P g (trio.step D 1).1 t :=
    ⟨_,_,.mk hf (ht.child hm 1).1 (isOT_app_left hot),
      by rw [← List.append_assoc];exact hc,rfl⟩
  have hl : rank (trio.step D 1) < rank D := BMRank.decrease ⟨hn,_,rfl⟩
  rw [hx,wrap,← app_assoc] at hr ⊢
  have ho : isOT t = true := ot_prefix hr.ot
  constructor
  · have hv := ih _ hl hp ho
    rw [hc] at hv
    apply Woods.by_fs D.2 hr (cof_succ_arg _ _)
    intro n
    rw [hd,fs_succ_arg]
    have ht' : Tree (graft (P++L) (expand M 0)) t := by
      rw [expand_zero_last hm hz]
      rw [expand_zero_last hm hz] at hv
      exact hv
    exact Lift.copies_tree ht' ⟨ho,_,_,rfl⟩ (hd' ▸ D.2.1) he n
  intro E ha' _ hlt
  refine ⟨trio.step D 1,?_,hl,_,hp,ho⟩
  have he := Peel.lex.mp hlt
  rw [hh] at he
  rcases Snoc.no_gap ha' (by rw [hc];simp [ha.1]) he with he|he
  · rw [show E = trio.step D 1 from Subtype.ext he]
  exact (Peel.lex.mpr he).le



end Ytosk.Inverse.Grove

namespace Ytosk.Inverse.Grove
open Fan (mult_mass peak_fs peak_cof below_bound sky_eq Packet allowed face snow train cost bound Safe safe_child pieces_lt bound_le
  to_node cost_more cost_app cost_nil cost_mem snow_eq snow_root snow_ot snow_node
  chain_shift chain_lift train_shift train_lift face_train train_read train_floor)
open T Levels Forest
open Deep (Small Reading ground idx_lt idx_ne Fleet shift shift_back shift_zero shift_row shift_next shift_ground)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Scheme (Induct Solved solved_of_cover cap_solved)
open BMRank (rank)
open Relation
open Graft hiding endArg
open Mountain (Increasing Between)
open Pier (endArg)
variable {D E : trio.State}

open Nested (cap_tree increasing)
theorem resolve (s : After.Base P g) (h : Rep P g D.1 t) (ho : isOT t = true) :
    Solved P (Rep P g) D t := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    have ih : Induct (Rep P g) D := fun E he _ hg hx => (rec E (BMRank.rank_lt_iff.mp he) hg hx).1
    have hr := (h.data s D.2 ho).2.2
    obtain ⟨_,_,hb,hd,rfl⟩ := h
    obtain ⟨L,x,b,M,y,rfl,rfl,hf,ht,hot⟩ := hb.unpack
    by_cases hm : M = []
    · subst M
      have he : y = z := by rw [← ht.eval];rfl
      rw [lift_nil,List.append_nil] at hd
      rw [he,app_z_right] at hr ⊢
      cases hf with
      | root =>
        rw [List.append_nil] at hd
        refine ⟨hd.symm ▸ s.seed.tree,?_⟩
        intro E _ hp he
        have hx := Peel.lex.mp he
        rw [hd] at hx
        exact (seqlex_irrefl _ (TRIO.seqlex_trans hp hx)).elim
      | snoc hp hg hv hn hh =>
        exact positive s.seed.atomic hp (.mk hg hv hn) hh hd hr ih
    by_cases hz : col M (M.length-1) = (0,0,0)
    · rw [← List.append_assoc] at hd
      exact hf.succ s ht hot hm hz hd hr ih
    exact (hf.change (by decide) ht (Tower.limit_cof ht hm hz).2 hot).solve ht hm hz hd hr ih

#print axioms resolve
end Ytosk.Inverse.Grove

