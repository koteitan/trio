import Inverse.FanCopies

/-! # Branches in and after a repeated pair -/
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

open Normal (leaf_cof leaf_fs idx_succ)
open Deep (nat_lt spike_cof spike_fs)
open Nested (upper_mono)
open Mountain (shape_floor no_pile)
open Climb (spike)

theorem empty_tag (g : T) (d s : Nat) : Run g (idx s) d [(d,s+2,1)] Lift.W Lift.W :=
  (Bundle.nil (m := 0)).attach (Run.sky (g := g) (d := d+1)).body (z_lt_psi _ _ _) (by decide)
    (.inl (.inl rfl))

theorem mult_mass (m : Nat) : Mass (mulT ridge (m+1)) := by
  refine ⟨March.mult_ot _,?_,?_⟩
  · rw [mulT];exact (Mountain.upper_ge _).trans (le_app_self _ _)
  intro q hq
  rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact Mountain.upper_ge _

theorem suppressed (g : T) (d s m : Nat) :
    Run g (idx s) d (March.chain d (s+1) (m+1) ++ [(d,s+2,1)])
      (mulT ridge (m+1)) (mulT ridge (m+1)) := by
  have hh := Run.ridgeCase (d := d) (r := s) (m := m) (k := 0) (g := g)
  rw [snow,show Mountain.bare 0 = [] from rfl,cost_nil] at hh
  exact hh

theorem dropped (s m : Nat) (x : T) (hh : Mass x) (ho : isOT (app (mulT ridge (m+1)) x) = true) :
    Close (idx s) (app (mulT ridge (m+1)) x) (mulT ridge (m+1)) := by
  have hx := mult_mass m
  have hu : Mass (app (mulT ridge (m+1)) x) := by
    refine ⟨ho,hx.ge.trans (le_app_self _ _),?_⟩
    intro q hq
    rw [summands_app] at hq
    exact (List.mem_append.mp hq).elim (hx.mem _) (hh.mem _)
  refine .inr ⟨⟨(app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr
    ((z_le _).lt_of_ne hh.ne.symm)),?_⟩,mass_high hu _,mass_high hx _⟩
  intro u c _ _ q hq
  exact .inl (comps_lt (March.mult_root _) _ (comps_mono (z_le _) hq)).le

theorem mass_one {x : T} (h : isOT (upper x) = true) : Mass (upper x) :=
  ⟨h,Mountain.upper_ge _,fun _ hq => by rw [List.mem_singleton.mp hq];exact Mountain.upper_ge _⟩

theorem peak_fs (m s : Nat) (x : T) : fs (peak m (s+1)) x = carry m (upper x) := by
  rw [March.peak,carry,fs_app _ (by simp [prior,upper])]
  exact congrArg _ (spike_fs s x)

theorem peak_cof (m s : Nat) : cof (peak m (s+1)) = .big (natT (s+1)) := by
  rw [March.peak,carry,cof_app _ (by simp [prior,upper])]
  exact spike_cof _

inductive Branch (g : T) : Nat → T → Nat → Mat → Nat → T → Prop
  | leaf {k : Nat} {a x b : T} {d : Nat} {L : Mat} :
      Run g a d L x b → Edge a x b k z →
      Branch g k a d L d (app b (node k z))
  | up {k : Nat} {a x b y : T} {d e r : Nat} {L R : Mat} :
      Run g a d L x b → Branch g k (idx r) (d+1) R e y → natT k < idx r → Edge a x b r y →
      Branch g k a d (L ++ (d,r+1,0)::R) e (feed a b r y)

  | peak {k s d m : Nat} : k = s+1 →
      Branch g k (idx s) d (March.chain d (s+1) m ++ [(d,s+2,1)]) (d+1) (March.peak m (s+1))
  | tag {k s d e m : Nat} {S : Cargo} {A : Mat} {y : T} :
      Bundle g m s S → Branch g k wT (d+1) A e y → k ≤ s → y < bound m s → isOT (app (cost m S) (upper y)) = true →
      Branch g k (idx s) d (train d (s+1) m S ++ (d,s+2,1)::A) e (app (cost m S) (upper y))

theorem Branch.full (h : Branch g k a d A e y) :
    ∃ x, Run g a d (A ++ [(e,k+1,0)]) x y := by
  induction h with
  | @peak s d m he =>
    subst k
    rw [List.append_assoc,← show Port.core d (s+1) = [(d,s+2,1)] ++ [(d+1,s+2,0)] from rfl,← March.chain_end]
    exact ⟨_,.peak⟩
  | leaf hp hf => rw [← hf.leaf]; exact ⟨_,hp.attach .nil hf⟩
  | up hp _ _ hf ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]; exact ⟨_,hp.attach h hf⟩
  | tag hs hh _ hy ho ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach h.body hy ho (.inr (by intro he;have := h.body.sky_empty.mpr he;simp at this))⟩

theorem Branch.data (h : Branch g k a d A e y) :
    isOT (psi a y z) = true ∧ cof y = .big (natT k) ∧ Tail (natT k) y := by
  induction h with
  | @peak s d m he =>
    subst k
    refine ⟨March.peak_node _ _ _,peak_cof m s,.inr ⟨wT,node (s+1) z,?_,by simp [node],
      not_succ_of_cof_big (leaf_cof _)⟩⟩
    rw [March.peak,carry,last_app _ (by simp [prior,upper])];rfl
  | @leaf a x b d L _ hf =>
    refine ⟨hf.leaf ▸ hf.parent,?_,.inl ?_⟩
    · rw [cof_app _ (show node k z ≠ z by simp [node]),leaf_cof]
    rw [last_app _ (show node k z ≠ z by simp [node]),node,idx_succ];rfl
  | @up _ _ _ y _ _ _ _ _ _ _ hl hf ih =>
    obtain ⟨_,hc,ht⟩ := ih
    have hn := show y ≠ z from fun e => by rw [e] at hc; contradiction
    exact ⟨hf.parent,cof_step hf.child (cof_psi_pass hn hc hl),
      hf.tail ht hn (not_succ_of_cof_big hc)⟩


  | @tag s d e m S A y hs h hk hcap ho ih =>
    obtain ⟨ht,hc,_⟩ := ih
    obtain ⟨_,hr⟩ := h.full
    have hb := hs.more (hr.body.move 0) hcap ho (.inr (by intro he;rw [he] at hc;contradiction))
    have hh := hb.toPacket.node
    rw [cost_more] at hh
    have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
    refine ⟨hh,?_,.inr ⟨wT,y,?_,hn,not_succ_of_cof_big hc⟩⟩
    · rw [cof_app _ (by simp [upper])]
      exact cof_psi_pass hn hc (nat_lt k)
    rw [last_app _ (by simp [upper])];rfl

theorem Branch.drop (h : Branch g k a d A e y) (ha : isOT a = true) :
    ∃ x v, Run g a d A x v ∧ isOT (psi a v z) = true ∧ Close a y v ∧ v ≤ fs y one := by
  induction h with
  | @peak s d m he =>
    subst k
    cases m with
    | zero =>
      refine ⟨_,_,empty_tag _ _ _,to_node (show isOT (psi z Lift.W z) = true by decide) s,?_,?_⟩
      · exact .inl ⟨lhd_psi _ (lhd_zero (by simp [node])),z,wT,Om (idx (s+1)),Lift.W,rfl,rfl,.inr (.inl ⟨z,rfl⟩)⟩
      rw [peak_fs];exact (show Lift.W ≤ upper one by decide)
    | succ m =>
      refine ⟨_,_,suppressed _ _ _ _,to_node (March.mult_root _) _,
        dropped s m _ (Ramp.prior_mass _) (March.peak_ot (m+1) (s+1)),?_⟩
      rw [peak_fs];exact le_app_self _ _
  | @leaf a x b d L hp hf =>
    have ho := hf.parent
    rw [hf.leaf] at ho
    have hn : node k z ≠ z := by simp [node]
    refine ⟨x,b,hp,ot_prefix ho,.inl ⟨?_,b,idx k,z,z,rfl,by simp,.inl rfl⟩,?_⟩
    · simpa using lhd_app b (lhd_zero (η := z) hn)
    rw [fs_app _ hn,leaf_fs]
    exact le_app_self _ _
  | @up a x b y d e r L R hp hr hl hf ih =>
    obtain ⟨w,v,hw,ho,hh,hv⟩ := ih (isOT_natT _)
    obtain ⟨hf',hh'⟩ := hf.close ha ho hh
    exact ⟨_,_,hp.attach hw hf',hf'.parent,hh',hf.bound hr.data.2.1 hl hr.data.2.2 ho hv⟩
  | @tag s d e m S A y hs h hk hcap ho ih =>
    obtain ⟨_,v,hv,ht,hc,hb⟩ := ih (by decide)
    have hl := hc.soft
    have hx : isOT (app (cost m S) (upper v)) = true := by
      apply isOT_app_of hs.ot ht
      intro q hq
      exact (upper_mono hl.1).le.trans (summand_ge_of_app ho hq)
    by_cases hn' : allowed m S ∨ v ≠ z
    case neg =>
      have hm := (not_or.mp hn').1
      have hz := not_not.mp (not_or.mp hn').2
      obtain ⟨hm0,hS⟩ := not_or.mp hm
      obtain rfl := not_not.mp hS
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have he := hv.body.sky_empty.mpr hz
      subst A
      rw [train,show row d (s+1) [] = [] from rfl,List.append_nil,cost_nil]
      rw [cost_nil] at ho
      refine ⟨_,_,suppressed _ _ _ _,to_node (March.mult_root _) _,
        dropped _ _ _ (mass_one (isOT_app_right ho)) ho,?_⟩
      rw [fs_app _ (by simp [upper])];exact le_app_self _ _
    have ho' := (hs.more (hv.body.move 0) (hl.1.trans hcap) hx hn').toPacket.node
    rw [cost_more] at ho'
    refine ⟨_,_,hs.attach hv.body (hl.1.trans hcap) hx hn',ho',.inl ⟨lhd_app _ (hl.psi _),
      _,_,_,_,rfl,rfl,.inr (.inl ⟨v,rfl⟩)⟩,?_⟩
    have hc := h.data.2.1
    have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,upper,fs_psi_pass hn hc (nat_lt k)]
    exact app_le_app_left _ (upper_mono.monotone hb)

/-- An entire copy beginning at the row-one parent. -/

def Piece (g : T) (k d : Nat) (M : Mat) (v : T) : Prop :=
  ∃ L x, M = (d,k+1,0)::L ∧ Run g (idx k) (d+1) L x v ∧ isOT (node k v) = true

theorem Piece.ot (h : Piece g k d M v) : isOT (node k v) = true := by
  obtain ⟨_,_,_,_,ho⟩ := h; exact ho

theorem Branch.fill (h : Branch g (k+1) a d A e y) (ha : idx k ≤ a) (hg : Piece g k e M v)
    (hp : isOT (psi a (fs y (node k v)) z) = true) :
    ∃ x, Run g a d (A ++ M) x (fs y (node k v)) := by
  have hv : Valid (node (k+1) z) (node k v) := by
    refine ⟨hg.ot,?_⟩
    rw [leaf_cof]; simpa only [node,← idx_succ] using Normal.leaf_lt k v
  induction h with
  | @peak s d m he =>
    obtain rfl := Nat.succ.inj he
    rw [peak_fs] at hp ⊢
    have hd := below_bound hp
    obtain ⟨R,w,rfl,hr,ht⟩ := hg
    have he : feed wT z k v = node k v :=
      step_append ht ht (fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim)
    have hf : Edge wT z z k v :=
      .inl ⟨fun _ h => ((idx_lt k).not_gt h).elim,.inl ⟨ht,by rw [he];exact isOT_app_right (isOT_arg hp),
        ht,ht,fun h => (h rfl).elim,fun _ _ _ h => (idx_ne _ h.symm).elim⟩⟩
    have hu := (Run.sky (d := d+1)).attach hr hf
    rw [he] at hu
    rw [List.append_assoc,List.singleton_append]
    have hh := (Bundle.nil (g := g) (r := k) (m := m)).attach hu.body hd
      (by rw [cost_nil];exact isOT_arg hp) (.inr (by simp [node]))
    rw [cost_nil,train,show row d (k+1) [] = [] from rfl,List.append_nil] at hh
    exact ⟨_,hh⟩
  | @tag s d e m S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (nat_lt _)] at hp ⊢
    have ht := isOT_app_right (isOT_arg hp)
    obtain ⟨_,hr⟩ := ih (idx_lt k).le hg ht
    have hh : Valid y (node k v) := by
      unfold Valid at hv ⊢;rw [hc];rw [leaf_cof] at hv;exact hv
    have hl := (fs_ot_lt (isOT_arg h.data.1) hh).2
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach hr.body (hl.trans hcap) (isOT_arg hp) (.inr (by
      intro he;have := hr.body.sky_empty.mpr he;obtain ⟨_,_,rfl,_⟩ := hg;simp at this))⟩
  | @leaf a x b d L h hf =>
    obtain ⟨R,w,rfl,hr,ho⟩ := hg
    rw [fs_app _ (by simp [node]),leaf_fs] at hp ⊢
    obtain ⟨hf',he⟩ := hf.insert ha ho hp
    rw [← he]; exact ⟨_,h.attach hr hf'⟩
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,ht⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hn := cof_psi_pass hy hc hl
    have hv' : Valid (node r y) (node k v) := by
      unfold Valid at hv ⊢
      rw [show cof (node r y) = _ from hn]; rw [leaf_cof] at hv; exact hv
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y (node k v) < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl ht (by simp [node] : node k v ≠ z)
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT (k+1)) from
      cof_step hf.child hn)] at he
    rw [he] at hp ⊢
    obtain ⟨_,hg'⟩ := ih (le_of_lt hl) hg ho
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,h.attach hg' (hf.replace ho hl' hp)⟩

theorem Branch.fill_zero (h : Branch g 0 a d A e y) (ht : Tree M v) (hn : v ≠ z)
    (hp : isOT (psi a (fs y v) z) = true) :
    Body g a d (A ++ liftBy e M) (fs y v) := by
  induction h with
  | @leaf a x b d L h hf =>
    rw [fs_app _ (by simp [node]),leaf_fs]
    refine .mk h ht (isOT_app_of h.ot ht.data.2.2.ot ?_)
    intro q hq
    exact (head_le_self _).trans ((val_lt_Om1 (Tower.val ht)).le.trans (summand_ge_of_app hf.raw hq))
  | @up a x b y d e r L R h hu hl hf ih =>
    obtain ⟨_,hc,hq⟩ := hu.data
    have hy : y ≠ z := by intro e; rw [e] at hc; contradiction
    have hv' : Valid (node r y) v := by
      refine ⟨ht.data.2.2.ot,?_⟩
      rw [node,cof_psi_pass hy hc hl]; exact val_lt_Om1 (Tower.val ht)
    obtain ⟨ho,hs⟩ := fs_ot_lt hf.child hv'
    rw [node,fs_psi_pass hy hc hl] at ho hs
    have hl' : fs y v < y := by
      rcases psi_lt_psi_z_iff.mp hs with he|he
      · exact (lt_irrefl _ he).elim
      exact he.2
    have he := hf.pass hy hc hl hq hn
      (by rw [fsD_eq_fs hc];exact ho) (by rw [fsD_eq_fs hc];exact hl')
    rw [fsD_eq_fs hc,fsD_eq_fs (show cof (feed a b r y) = .big (natT 0) from
      cof_step hf.child (cof_psi_pass hy hc hl))] at he
    rw [he] at hp ⊢
    rw [List.append_assoc,List.cons_append]
    exact (h.join (ih ho) (hf.replace ho hl' hp)).body


  | peak he => contradiction
  | @tag s d e m S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (by decide)] at hp ⊢
    have ht' := isOT_arg hp
    have hh := ih (isOT_app_right ht')
    rw [List.append_assoc,List.cons_append]
    have hl := (fs_ot_lt (isOT_arg h.data.1) (η := v)
      ⟨ht.data.2.2.ot,by rw [hc];exact val_lt_Om1 (Tower.val ht)⟩).2
    exact (hs.attach hh (hl.trans hcap) ht' (.inr (by
      intro he;have hj := hh.sky_empty.mpr he;have hx := congrArg List.length (List.append_eq_nil_iff.mp hj).2
      rw [Groups.lift_length,List.length_nil] at hx;apply hn;rw [← ht.eval,List.length_eq_zero_iff.mp hx];rfl))).body

#print axioms Branch.fill_zero
#print axioms Branch.drop
#print axioms Branch.fill
end Ytosk.Inverse.Fan
