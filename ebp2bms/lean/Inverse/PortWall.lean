import Inverse.CrestLine

/-! # Empty markers after nonempty payloads -/
namespace Ytosk.Inverse.Port
open T Levels Forest Ramp
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (upper reset tags shelf shelf_gt shelf_cut bare bare_row bare_weight
  weight row Cargo Link Mass Between weight_mem box repeated repeated_weight repeated_row)
open Groups (liftBy Sound)
variable {g a x y b t w : T} {r d n k s e : Nat} {A B L M N P R : Mat} {S U : Cargo}

theorem value_append (U S : Cargo) : value (U++S) = app (value U) (weight S) := by
  rw [value_eq,Mountain.weight_app,← app_assoc];rfl

theorem value_more (U : Cargo) (M : Mat) (x : T) : value (U++[(M,x)]) = app (value U) (upper x) := by
  rw [value_append,weight,weight,app_z_right]

theorem train_append (d r : Nat) (U S : Cargo) :
    train d r (U++S) = train d r U ++ row d r S := by
  rw [split,Mountain.row_app,← List.append_assoc];rfl

theorem train_more (d r : Nat) (U : Cargo) (M : Mat) (x : T) :
    train d r (U++[(M,x)]) = train d r U ++ box d r M := by
  rw [split,Mountain.row_snoc,← List.append_assoc];rfl

theorem Valid.left (h : Valid (U++S)) : Valid U := by
  have ho := h.ordered
  rw [value_append] at ho
  exact ⟨h.toBundle.left,h.first.left,isOT_app_left ho⟩

theorem Valid.more (h : Valid U) (ht : Tree M x) (hn : U ≠ [] ∨ M ≠ [])
    (ho : isOT (app (value U) (upper x)) = true) : Valid (U++[(M,x)]) := by
  refine ⟨h.toBundle.more ht ?_,?_,by rw [value_more];exact ho⟩
  · rw [value_eq,app_assoc] at ho
    exact isOT_app_right ho
  rcases hn with hn|hn
  · exact h.first.extend hn
  cases U with
  | nil => rintro m S h;cases h;exact hn
  | cons => exact h.first.extend (by simp)

theorem Valid.copies (h : Valid U) (ht : Tree M x) (hn : U ≠ [] ∨ M ≠ []) (n : Nat)
    (ho : isOT (app (value U) (mulT (upper x) n)) = true) : Valid (U++repeated M x n) := by
  refine ⟨h.toBundle.more_copies ht _ ?_,?_,by rw [value_append,repeated_weight];exact ho⟩
  · rw [value_eq,app_assoc] at ho
    exact isOT_app_right ho
  rcases hn with hn|hn
  · exact h.first.extend hn
  cases U with
  | nil =>
    cases n with
    | zero => simp [First,repeated]
    | succ n => rintro m S h;cases h;exact hn
  | cons => exact h.first.extend (by simp)

def path (d r : Nat) (U : Cargo) (n : Nat) (Q : Mat) :=
  rises d (r+1) U n ++ block (r+n) (d+n) Q

theorem path_next (d r : Nat) (U : Cargo) (n : Nat) (Q : Mat) :
    path d r U (n+1) Q = block r d (train (d+1) (r+1) U) ++ path (d+1) (r+1) U n Q := by
  rw [path,rises_next,List.append_assoc,path,show d+(n+1) = d+1+n by omega,
    show r+(n+1) = r+1+n by omega];rfl

theorem between (h : Valid U) (A : Mat) (d r n : Nat) :
    Between (A ++ unit d (r+1) U ++ [(d+1,r+2,1)]) (A ++ path d r U (n+1) []) n := by
  refine ⟨block (r+(n+1)) (d+(n+1)) [],train (d+(n+1)+1) (r+(n+1)+1) U,?_,?_⟩
  · rw [expand_rises _ _ _ _ h.sound,List.append_assoc];rfl
  rw [expand_rises _ _ _ _ h.sound,rises_end,path,show r+1+(n+1) = r+(n+1)+1 by omega]
  simp only [List.append_assoc]
  rfl

theorem Valid.order (h : Valid U) (r : Nat) (ho : isOT (Levels.node r y) = true) :
    isOT (app (weight (load U)) (Levels.node r y)) = true := by
  apply isOT_app_of (h.ordered) ho
  intro q hq;exact (Normal.small_node _ _).le.trans (weight_mem hq)

theorem Valid.shelf_ot (h : Valid U) (ha : isOT (psi a (weight (load U)) z) = true)
    (hle : S = [] ∨ S = load U) :
    isOT (psi a (shelf (load U) r S) z) = true := by
  have hs : isOT (Levels.node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact h.node _
  refine isOT_psi_iff.mpr ⟨(isOT_psi_iff.mp ha).1,h.order r hs,rfl,z_le _,?_⟩
  intro q hq
  rw [shelf,comps_app] at hq
  refine lt_of_le_of_lt ?_ (shelf_gt (load U) r S)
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

theorem Valid.link (h : Valid U) (ha : isOT (psi a (weight (load U)) z) = true)
    (hle : S = [] ∨ S = load U) :
    Link a (weight (load U)) (weight (load U)) r (weight S) ∧ feed a (weight (load U)) r (weight S) = shelf (load U) r S := by
  have hl : weight S ≤ weight (load U) := by rcases hle with rfl|rfl;exact z_le _;exact le_rfl
  have hs : isOT (Levels.node r (weight S)) = true := by rcases hle with rfl|rfl;exact isOT_om.mpr (isOT_natT _);exact h.node _
  have ho := hs
  have ht := h.order r ho
  have he : feed a (weight (load U)) r (weight S) = shelf (load U) r S :=
    step_append ho ht (fun h => (hl.not_gt h).elim)
  refine ⟨⟨?_,.inl ⟨ho,by rw [he];exact h.shelf_ot ha hle,ht,ht,fun _ h => (hl.not_gt h).elim,?_⟩⟩,he⟩
  · intro h _
    exact hl.trans_lt (by rw [h];decide)
  intro h hh;exact (hl.not_gt (h ▸ hh)).elim

theorem Valid.erase (h : Valid U) (ha : isOT (psi a (weight (load U)) z) = true)
    (hl : a < idx r) (hr : r < s) (hle : S = [] ∨ S = load U) :
    Link a (weight (load U)) (weight (load U)) r (shelf (load U) s S) ∧ feed a (weight (load U)) r (shelf (load U) s S) = shelf (load U) s S := by
  have hh := h.shelf_ot (r := s) (a := idx r) (h.node r) hle
  have he : feed a z r (shelf (load U) s S) = shelf (load U) s S := by
    rw [feed,step,if_pos ⟨(z_le _).trans_lt (shelf_gt (load U) s S),psi_lt_psi_z_iff.mpr (.inl hl)⟩,
      H,show add (idx r) one = idx (r+1) from nat_succ _,shelf_cut hr,sub,
      if_neg (show ¬ lt (psi (idx r) (shelf (load U) s S) z) (psi (idx r) (shelf (load U) s S) z) = true from lt_irrefl' _),sub,add_z_right]
  have hv := h.shelf_ot (r := s) ha hle
  have hf : Frame a (weight (load U)) z r (shelf (load U) s S) := ⟨hh,he.symm ▸ hv,h.order r hh,hh,
    fun h => (h rfl).elim,fun _ _ _ h => (hl.ne h).elim⟩
  refine ⟨?_,(reset hl (shelf_gt (load U) s S)).trans he⟩
  have hp := h.mass
  exact ⟨fun h => (hp.ne h).elim,.inr ⟨hp,hl,⟨_,rfl,by simp [Levels.node],Normal.small_node _ _⟩,hf⟩⟩


theorem Valid.climb (h : Valid U) (hn : U ≠ []) (ha : isOT (psi a (value U) z) = true) (hl : a < idx r)
    (hp : Run g a d A (value U) (value U)) (hle : S = [] ∨ S = load U) (n : Nat)
    (ht : Run g (idx (r+n)) (d+n+1) L (weight S) (weight S)) :
    ∃ x, Run g a d (A ++ path d r U n L) x (shelf (load U) (r+n) S) := by
  induction n generalizing d r a A with
  | zero =>
    obtain ⟨hf,he⟩ := h.link (r := r) ha hle
    rw [Nat.add_zero,← he]
    exact ⟨_,hp.attach ht (.inl hf)⟩
  | succ n ih =>
    rw [show r+n.succ = r+1+n by omega,show d+n.succ = d+1+n by omega] at ht
    obtain ⟨_,hx⟩ := ih (a := idx r) (r := r+1) (d := d+1) (h.node r)
      (Strip.mono (by omega)) (.ship h hn) ht
    rw [show r+1+n = r+(n+1) by omega] at hx
    obtain ⟨hf,he⟩ := h.erase ha hl (show r < r+(n+1) by omega) hle
    rw [← he,path_next]
    exact ⟨_,hp.attach hx (.inl hf)⟩

theorem Valid.piece (h : Valid U) (hn : U ≠ []) (g : T) (d r n : Nat) :
    Piece g r d (path d r U (n+1) []) (fs (app (value U) Lift.W) (natT (r+n+2))) := by
  obtain ⟨x,hx⟩ := h.climb hn (a := idx r) (r := r+1) (d := d+1) (g := g)
    (h.node r) (Strip.mono (by omega)) (.ship h hn) (.inl rfl) n .nil
  rw [path_next,fs_app _ (by decide),Mountain.fs_W,show r+n+2 = r+1+n+1 by omega]
  exact ⟨_,_,rfl,hx,h.shelf_ot (r := r+1+n) (h.node r) (.inl rfl)⟩

theorem Valid.wall (h : Valid U) (hn : U ≠ []) (hp : Run g a d L x b)
    (hf : Edge a x b r (app (value U) Lift.W)) :
    Wall g a d (L ++ (unit d (r+1) U ++ [(d+1,r+2,1)])) (feed a b r (app (value U) Lift.W)) := by
  have hv := h.more Normal.empty_tree (.inl hn) (isOT_arg hf.child)
  have hmass := hv.mass
  rw [value_more] at hmass
  have hc : cof (app (value U) Lift.W) = .omega := by rw [cof_app _ (by decide)];rfl
  have hc' : cof (feed a b r (app (value U) Lift.W)) = .omega := by
    rcases step_cases (a := a) (b := b) hf.child with ⟨p,he⟩|⟨he,_⟩
    · rw [feed,he,cof_app _ (by simp)]
      exact (omega_psi _ hc 0).1
    rw [feed,he];exact hc
  refine ⟨hc',Nested.increasing hc',?_⟩
  intro n
  let j := r+n+2
  have hj : n+1 < j := by unfold j;omega
  obtain ⟨R,w,hq,hu,ho⟩ := h.piece hn g d r n
  have hs : Aligned (idx r) (app (value U) Lift.W) (fs (app (value U) Lift.W) (natT j)) := by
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
  refine ⟨j,L++path d r U (n+1) [],hj,?_,by rw [he];exact ha,?_⟩
  · rw [he,hq]
    exact (hp.attach hu hf').body
  intro P;rw [← List.append_assoc,← List.append_assoc];rw [← List.append_assoc];exact between h ..

#print axioms Valid.wall
end Ytosk.Inverse.Port
