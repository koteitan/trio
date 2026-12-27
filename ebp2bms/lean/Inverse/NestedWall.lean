import Inverse.NestedActive

/-! # Between consecutive expansions of a final empty marker -/
namespace Ytosk.Inverse.Nested
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Mountain (Increasing Between upper_limit stable_upper shelf shelf_gt shelf_cut reset span
  span_next mass_inc fs_W unitRow weight_snoc rises_end rises)

theorem Edge.omega (h : Edge a x b r y) (hc : cof y = .omega) (hs : Stable y (fs y (natT (n+1)))) :
    let u := feed a b r y
    let v := fs y (natT (n+1))
    cof u = .omega ∧ Edge a x b r v ∧ fs u (natT (n+1)) = feed a b r v ∧ Stable u (feed a b r v) := by
  obtain ⟨ha,hf,hh⟩ := h.toLink.omega hc hs
  exact ⟨ha,⟨hf,h.sky⟩,hh⟩

theorem Bundle.node (h : Bundle g S) (r : Nat) : isOT (Levels.node r (weight S)) = true :=
  h.toPacket.node r

structure Wall (g a : T) (d : Nat) (M : Mat) (y : T) : Prop where
  limit : cof y = .omega
  inc : Increasing y
  move : ∀ n, ∃ j R, n < j ∧ Body g a d R (fs y (natT j)) ∧ Stable y (fs y (natT j)) ∧
    ∀ P, Between (P ++ M) (P ++ R) n

theorem Wall.up (hp : Run g a d L x b) (h : Wall g (idx r) (d+1) R y)
    (hf : Edge a x b r y) : Wall g a d (L ++ block r d R) (feed a b r y) := by
  have step (n : Nat) : ∃ j Q, n < j ∧
      cof (feed a b r y) = .omega ∧ Body g a d Q (fs (feed a b r y) (natT j)) ∧
      Stable (feed a b r y) (fs (feed a b r y) (natT j)) ∧
      ∀ P, Between (P++(L ++ block r d R)) (P++Q) n := by
    obtain ⟨j,Q,hj,hq,hs,he⟩ := h.move n
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨hc,hf',hh,hs'⟩ := hf.omega h.limit hs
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

theorem Bundle.order (hb : Bundle g U) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight U) (Levels.node r y)) = true := by
  apply isOT_app_of hb.ot ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem Bundle.shelf_ot (h : Bundle g U) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) (r : Nat) :
    isOT (psi a (shelf U r S) z) = true := by
  have hs : Bundle g S := by rcases hle with rfl|rfl;exact .nil;exact h
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order r (hs.node r),rfl,z_le _,?_⟩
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

theorem Bundle.link (h : Bundle g U) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) (r : Nat) :
    Link a (weight U) (weight U) r (weight S) ∧ feed a (weight U) r (weight S) = shelf U r S := by
  have hl : weight S ≤ weight U := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : Bundle g S := by rcases hle with rfl|rfl;exact .nil;exact h
  have ho := hs.node r
  have ht := h.order r ho
  have he : feed a (weight U) r (weight S) = shelf U r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact h.shelf_ot ha hle _,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem Bundle.erase (h : Bundle g U) (ha : isOT (psi a (weight U) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = U) :
    Link a (weight U) (weight U) r (shelf U s S) ∧ feed a (weight U) r (shelf U s S) = shelf U s S := by
  have hh := h.shelf_ot (a := idx r) (h.node _) hle s
  have he : feed a z r (shelf U s S) = shelf U s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt U s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf U s S) z) (psi (idx r) (shelf U s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := h.shelf_ot ha hle s
  have hf : Frame a (weight U) z r (shelf U s S) := ⟨hh,he.symm ▸ hv,h.order r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt U s S)).trans he⟩
  by_cases hn : U = []
  · subst U;exact ⟨fun _ _ => Normal.small_node _ _,.inl hf⟩
  have hp := h.mass hn
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩

theorem Bundle.climb (h : Bundle g U) (ha : isOT (psi a (weight U) z) = true) (hl : a < idx r)
    (hp : Run g a d A (weight U) (weight U)) (hle : S = [] ∨ S = U) (n : Nat) :
    ∃ x, Run g a d (A ++ span d r U n S) x (shelf U (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.link ha hle r
    have hs : Bundle g S := by rcases hle with rfl|rfl;exact .nil;exact h
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach hs.run ⟨hf,fun he => (hl.not_ge (by rw [he];exact (idx_lt _).le)).elim⟩⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (h.node r) (Strip.mono (by omega)) h.run
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase ha hl (show r < r+(n+1) by omega) hle
    rw [← he,span_next]
    exact ⟨_,hp.attach hx ⟨hf,fun he => (hl.not_ge (by rw [he];exact (idx_lt _).le)).elim⟩⟩


theorem Bundle.piece (h : Bundle g U) (d r n : Nat) :
    Piece g r d (span d r U (n+1) []) (fs (app (weight U) Lift.W) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := h.climb (a := idx r) (r := r+1) (d := d+1) (g := g) (h.node r)
    (Strip.mono (by omega)) h.run (.inl rfl) n
  rw [span_next,fs_app _ (by decide),fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,h.shelf_ot (h.node _) (.inl rfl) _⟩

theorem Bundle.between (h : Bundle g U) (A : Mat) (d r n : Nat) :
    Between (A ++ unitRow d (r+1) U ++ [(d+1,r+2,1)]) (A ++ span d r U (n+1) []) n := by
  refine ⟨unitRow (d+(n+1)) (r+1+(n+1)) [], row (d+(n+1)+1) (r+1+(n+1)) U,?_,?_⟩
  · rw [expand_rises _ _ _ _ (by omega) h.carry,List.append_assoc];rfl
  rw [expand_rises _ _ _ _ (by omega) h.carry,rises_end]
  simp [span,unitRow,row]

theorem Bundle.wall {B : Mat} (h : Bundle g U) (hr : Run g a d B x b) (hf : Edge a x b r (app (weight U) Lift.W)) :
    Wall g a d (B ++ (unitRow d (r+1) U ++ [(d+1,r+2,1)])) (feed a b r (app (weight U) Lift.W)) := by
  have ht : weight (U++[([],z)]) = app (weight U) Lift.W := weight_snoc ..
  have hb : Bundle g (U++[([],z)]) := by
    exact h.more (Run.sky (g := g) (d := 0)).body (isOT_arg hf.child)
  have hpi : Mass (app (weight U) Lift.W) := ht ▸ hb.mass (by simp)
  have hh := hf.toLink.below hpi
  have he : feed a b r (app (weight U) Lift.W) = app b (Levels.node r (app (weight U) Lift.W)) := by
    apply hh.append
    by_cases hb : b = z
    · right
      exact (le_of_not_gt (fun ha => ((hf.plain hb ha).not_ge hpi.ge))).eq_or_lt.imp Eq.symm id
    exact .inl hb
  rw [he]
  have hc : cof (app (weight U) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have hc' : cof (app b (Levels.node r (app (weight U) Lift.W))) = .omega := by
    rw [cof_app _ (by simp [Levels.node])];exact (omega_psi _ hc 0).1
  refine ⟨hc',(mass_inc _).up hc b r,?_⟩
  intro n
  let j := r+n+2
  have hj : n < j := by unfold j;omega
  obtain ⟨R,w,hq,hu,ho⟩ := h.piece d r n
  have he' : fs (app b (Levels.node r (app (weight U) Lift.W))) (natT j) = app b (Levels.node r (fs (app (weight U) Lift.W) (natT j))) := by
    rw [fs_app _ (by simp [Levels.node]),Levels.node,(omega_psi _ hc _).2];rfl
  have hl := (omega_ot hpi.ot hc j).2
  change fs (app (weight U) Lift.W) (natT j) < _ at hl
  have ht : feed a b r (fs (app (weight U) Lift.W) (natT j)) = app b (Levels.node r (fs (app (weight U) Lift.W) (natT j))) := by
    apply step_append ho (Normal.smaller hh.ordered ho hl)
    intro hv h'
    have hz : Om a < Levels.node r (app (weight U) Lift.W) := lt_trans (show Om a < Levels.node r (fs (app (weight U) Lift.W) (natT j)) from h')
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩))
    by_cases hb : b = z
    · rcases psi_lt_psi_z_iff.mp hz with ha|⟨ha,_⟩
      · exact ((hf.plain hb ha).not_ge hpi.ge).elim
      obtain ⟨hh',hu⟩ := hh.first hb ((z_le _).trans_lt (show z < Lift.W by decide) |>.trans_le hpi.ge) hz ha
      rw [hb]
      exact prefc_of_le hh' hu ((z_le _).lt_of_ne (Normal.omega_pos hc (r+n+1)).symm) hl.le
    obtain ⟨hh',hu⟩ := hh.high hb (lt_trans hv hl) hz
    exact prehi_of_lt hh' hu hv hl
  have hp := hf.parent
  rw [he] at hp
  have hg := (omega_ot hp (omega_psi _ hc' 0).1 j).1
  rw [(omega_psi _ hc' _).2,he',← ht] at hg
  refine ⟨j,B++span d r U (n+1) [],hj,?_,?_,?_⟩
  · rw [he',← ht,hq]
    exact (hr.attach hu (hf.replace ho hl hg)).body
  · rw [he'];exact Normal.stable_node hh.ordered _
  intro P;rw [← List.append_assoc,← List.append_assoc,← List.append_assoc];exact h.between ..


def enclose (s d : Nat) (S : Cargo) (M : Mat) := row (d+1) (s+1) S ++ (d+1,s+2,1)::M

theorem through (P : Mat) (d s : Nat) (S : Cargo) (M : Mat) :
    P ++ enclose s d S M = (P ++ enclose s d S []) ++ M := by simp [enclose]

theorem Bundle.enclose (h : Bundle g S) (hm : Body g wT (d+2) M y)
    (ho : isOT (app (weight S) (upper y)) = true) (s : Nat) :
    Body g (idx s) (d+1) (Nested.enclose s d S M) (app (weight S) (upper y)) :=
  (h.attach hm ho s).body

theorem upper_step (hc : cof y = .omega) (ho : isOT (app b (upper y)) = true) (j : Nat) :
    isOT (app b (upper (fs y (natT j)))) = true ∧
    Stable (app b (upper y)) (app b (upper (fs y (natT j)))) := by
  have hh := upper_limit b hc
  have ht := (omega_ot ho hh.1 j).1
  rw [hh.2] at ht
  exact ⟨ht,stable_upper _ (by simp [upper]) (fun q hq => ⟨_,List.mem_singleton.mp hq⟩) ho⟩

theorem Wall.tag (hs : Bundle g S) (h : Wall g wT (d+2) M y)
    (ho : isOT (app (weight S) (upper y)) = true) :
    Wall g (idx s) (d+1) (enclose s d S M) (app (weight S) (upper y)) := by
  have hh := upper_limit (weight S) h.limit
  refine ⟨hh.1,?_,?_⟩
  · intro i j hij
    dsimp only
    rw [hh.2,hh.2]
    exact (app_lt_app_left_iff _).mpr (upper_mono (h.inc hij))
  intro n
  obtain ⟨j,R,hj,hr,_,he⟩ := h.move n
  refine ⟨j,enclose s d S R,hj,?_⟩
  rw [hh.2]
  obtain ⟨ht,hu⟩ := upper_step h.limit ho j
  refine ⟨hs.enclose hr ht _,hu,?_⟩
  intro P
  rw [through P d s S M,through P d s S R]
  exact he _

#print axioms Bundle.wall
#print axioms Wall.tag
end Ytosk.Inverse.Nested
