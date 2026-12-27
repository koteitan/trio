import Inverse.RampActive

/-! # Between consecutive expansions of a final empty marker -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Deep (Small Reading ground trail cap idx_lt idx_ne Packet Raw Fleet shift shift_back shift_zero shift_row shift_next shift_ground)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Nested (upper_mono app_lt)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Mountain (Increasing Between upper_limit stable_upper shelf shelf_gt shelf_cut reset span
  span_next mass_inc fs_W unitRow weight_snoc rises_end rises)

theorem Bundle.node (h : Bundle g r S) : isOT (Levels.node r (weight S)) = true :=
  h.toPacket.node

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

theorem Bundle.order (hb : Bundle g i U) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight U) (Levels.node r y)) = true := by
  apply isOT_app_of hb.ot ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem Bundle.shelf_ot (h : Bundle g r U) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) :
    isOT (psi a (shelf U r S) z) = true := by
  have hs : Bundle g r S := by rcases hle with rfl|rfl;exact .nil;exact h
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order r hs.node,rfl,z_le _,?_⟩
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

theorem Bundle.link (h : Bundle g r U) (ha : isOT (psi a (weight U) z) = true)
    (hle : S = [] ∨ S = U) :
    Link a (weight U) (weight U) r (weight S) ∧ feed a (weight U) r (weight S) = shelf U r S := by
  have hl : weight S ≤ weight U := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : Bundle g r S := by rcases hle with rfl|rfl;exact .nil;exact h
  have ho := hs.node
  have ht := h.order r ho
  have he : feed a (weight U) r (weight S) = shelf U r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact h.shelf_ot ha hle,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem Bundle.erase (h : Bundle g r U) (ha : isOT (psi a (weight U) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = U) :
    Link a (weight U) (weight U) r (shelf U s S) ∧ feed a (weight U) r (shelf U s S) = shelf U s S := by
  have hh := (h.raise hr.le).shelf_ot (a := idx r) h.node hle
  have he : feed a z r (shelf U s S) = shelf U s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt U s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf U s S) z) (psi (idx r) (shelf U s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := (h.raise hr.le).shelf_ot ha hle
  have hf : Frame a (weight U) z r (shelf U s S) := ⟨hh,he.symm ▸ hv,h.order r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt U s S)).trans he⟩
  by_cases hn : U = []
  · subst U;exact ⟨fun _ _ => Normal.small_node _ _,.inl hf⟩
  have hp := h.mass hn
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩

theorem Bundle.climb (h : Bundle g r U) (ha : isOT (psi a (weight U) z) = true) (hl : a < idx r)
    (hp : Run g a d A (weight U) (weight U)) (hle : S = [] ∨ S = U) (n : Nat) :
    ∃ x, Run g a d (A ++ span d r U n S) x (shelf U (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.link ha hle
    have hs : Bundle g r S := by rcases hle with rfl|rfl;exact .nil;exact h
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach hs.run (.inl hf)⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (h.raise (Nat.le_succ _)) h.node (Strip.mono (by omega)) h.run
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase ha hl (show r < r+(n+1) by omega) hle
    rw [← he,span_next]
    exact ⟨_,hp.attach hx (.inl hf)⟩


theorem Bundle.piece (h : Bundle g r U) (d n : Nat) :
    Piece g r d (span d r U (n+1) []) (fs (app (weight U) Lift.W) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := (h.raise (Nat.le_succ _)).climb (a := idx r) (r := r+1) (d := d+1) (g := g) h.node
    (Strip.mono (by omega)) h.run (.inl rfl) n
  rw [span_next,fs_app _ (by decide),fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,(h.raise (by omega : r ≤ r+1+n)).shelf_ot h.node (.inl rfl)⟩

theorem Bundle.between (h : Bundle g r U) (A : Mat) (d n : Nat) :
    Between (A ++ unitRow d (r+1) U ++ [(d+1,r+2,1)]) (A ++ span d r U (n+1) []) n := by
  refine ⟨unitRow (d+(n+1)) (r+1+(n+1)) [], row (d+(n+1)+1) (r+1+(n+1)) U,?_,?_⟩
  · rw [expand_rises _ _ _ h,List.append_assoc];rfl
  rw [expand_rises _ _ _ h,rises_end]
  simp [span,unitRow,row]

theorem Bundle.wall {B : Mat} (h : Bundle g r U) (hr : Run g a d B x b) (hf : Edge a x b r (app (weight U) Lift.W)) :
    Wall g a d (B ++ (unitRow d (r+1) U ++ [(d+1,r+2,1)])) (feed a b r (app (weight U) Lift.W)) := by
  have ht : weight (U++[([],z)]) = app (weight U) Lift.W := weight_snoc ..
  have hb : Bundle g r (U++[([],z)]) := by
    exact h.more (Run.sky (g := g) (d := 0)).body (z_lt_psi _ _ _) (isOT_arg hf.child)
  have hpi : Mass (app (weight U) Lift.W) := ht ▸ hb.mass (by simp)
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
    rw [fs_app _ (by decide),fs_W]
    refine .inr ⟨mass_high hpi r,fun h => (show Om (natT j) ≠ z by simp [Om]) (app_eq_z h).2,?_⟩
    intro q hq
    rw [summands_app] at hq
    rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    rcases List.mem_append.mp hq with hq|hq
    · exact ((Normal.small_node (r+1) z).trans_le (weight_mem hq)).asymm
    rw [List.mem_singleton.mp hq]
    exact (le_psi_sub (Strip.mono.monotone (show r+2 ≤ j by unfold j;omega))).not_gt
  obtain ⟨_,hf',he,ha⟩ := hf.aligned hc hs (by omega)
  refine ⟨j,B++span d r U (n+1) [],hj,?_,by rw [he];exact ha,?_⟩
  · rw [he,hq]
    exact (hr.attach hu hf').body
  intro P;rw [← List.append_assoc,← List.append_assoc,← List.append_assoc];exact h.between ..

open Deep (enclose through upper_step)
theorem Bundle.enclose (h : Bundle g s S) (hm : Body g wT (d+2) M y)
    (hl : y < cap s) (ho : isOT (app (weight S) (upper y)) = true) :
    Body g (idx s) (d+1) (Deep.enclose s d S M) (app (weight S) (upper y)) :=
  (h.attach hm hl ho).body

theorem Wall.tag (hs : Bundle g s S) (h : Wall g wT (d+2) M y)
    (hl : y < cap s) (ho : isOT (app (weight S) (upper y)) = true) :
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
  refine ⟨hs.enclose hr ((omega_ot (isOT_arg (isOT_app_right ho)) h.limit j).2.trans hl) ht,.inl hu,?_⟩
  intro P
  rw [through P d s S M,through P d s S R]
  exact he _

#print axioms Bundle.wall
#print axioms Wall.tag
end Ytosk.Inverse.Ramp
