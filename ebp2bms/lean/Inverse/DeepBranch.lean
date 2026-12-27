import Inverse.DeepCopies

/-! # A terminal finite-index column beneath any number of markers -/
namespace Ytosk.Inverse.Deep
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Nested (upper_mono app_lt)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Normal (leaf_cof leaf_fs idx_succ)
open Mountain (shape_floor no_pile reset)

theorem nat_lt (k : Nat) : natT k < wT := by
  cases k with
  | zero => decide
  | succ k => exact idx_lt k

theorem Edge.drop (h : Edge a x b r y) (ha : isOT a = true)
    (hc : isOT (node r v) = true) (hl : Lhd z v y) (hs : Shape (idx r) y v)
    (he : Mass v → ¬ Mass y → y = app v (node k z)) (hk : natT k < idx r)
    (hco : cof y = .big (natT k)) (ht : Tail (natT k) y) (hb : v ≤ fs y z) :
    Edge a x b r v ∧ Lhd z (feed a b r v) (feed a b r y) ∧
      Shape a (feed a b r y) (feed a b r v) ∧ feed a b r v ≤ fs (feed a b r y) z := by
  have hn : y ≠ z := by intro h;rw [h] at hco;contradiction
  by_cases hg : Frame a x b r y
  · obtain ⟨hf,hh,h'⟩ := hg.drop ha hc hl hs
    exact ⟨h.replace hc hl.1 hf.parent,hh,h',hg.bound hn hco hk ht hc hb⟩
  obtain ⟨hp,hu,hw,hf⟩ := h.cases.resolve_left hg
  have hv : b < v := by
    apply (shape_floor hs hw).lt_of_ne
    intro he'
    apply hg
    subst v
    rw [he hp (no_pile hw)] at h ⊢
    apply h.low hp (by simp [node])
    rw [show succ (idx r) = idx (r+1) from (Normal.idx_succ _).symm]
    change node k z < Om (idx (r+1))
    exact psi_lt_om_iff.mpr (Strip.mono (by
      by_contra! h
      exact hk.not_ge (Strip.mono.monotone (by omega))))
  obtain ⟨hf',hh,h'⟩ := hf.drop ha hc hl hs
  rw [reset hu hv,reset hu (above hw)]
  exact ⟨h.replace hc hl.1 (by rw [reset hu hv];exact hf'.parent),hh,h',
    hf.bound hn hco hk ht hc hb⟩


open Climb (spike)

theorem spike_cof (s : Nat) : cof (spike s) = .big (idx s) :=
  cof_psi_pass (by simp [Om]) (leaf_cof (s+1)) (idx_lt s)

theorem spike_fs (s : Nat) (t : T) : fs (spike s) t = upper t := by
  change fs (psi wT (node (s+1) z) z) _ = _
  rw [fs_psi_pass (by simp [node]) (leaf_cof (s+1)) (idx_lt s),leaf_fs];rfl

theorem spike_mass (s : Nat) : Mass (spike s) :=
  ⟨Climb.spike_ot _,Mountain.upper_ge _,fun q hq => by
    rw [List.mem_singleton.mp hq];exact Mountain.upper_ge _⟩

theorem empty_tag (g : T) (d s : Nat) : Run g (idx s) d [(d,s+2,1)] Lift.W Lift.W :=
  Bundle.nil.attach (Run.sky (g := g) (d := d+1)).body (z_lt_psi _ _ _) (by decide)

inductive Branch (g : T) : Nat → T → Nat → Mat → Nat → T → Prop
  | leaf {k : Nat} {a x b : T} {d : Nat} {L : Mat} :
      Run g a d L x b → Edge a x b k z →
      Branch g k a d L d (app b (node k z))
  | up {k : Nat} {a x b y : T} {d e r : Nat} {L R : Mat} :
      Run g a d L x b → Branch g k (idx r) (d+1) R e y → natT k < idx r → Edge a x b r y →
      Branch g k a d (L ++ (d,r+1,0)::R) e (feed a b r y)

  | peak {k s d : Nat} : k = s+1 →
      Branch g k (idx s) d [(d,s+2,1)] (d+1) (spike s)
  | tag {k s d e : Nat} {S : Cargo} {A : Mat} {y : T} :
      Bundle g s S → Branch g k wT (d+1) A e y → k ≤ s → y < cap s → isOT (app (weight S) (upper y)) = true →
      Branch g k (idx s) d (row d (s+1) S ++ (d,s+2,1)::A) e (app (weight S) (upper y))

theorem Branch.full (h : Branch g k a d A e y) :
    ∃ x, Run g a d (A ++ [(e,k+1,0)]) x y := by
  induction h with
  | peak he => subst k;exact ⟨_,.peak⟩
  | leaf hp hf => rw [← hf.leaf]; exact ⟨_,hp.attach .nil hf⟩
  | up hp _ _ hf ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]; exact ⟨_,hp.attach h hf⟩
  | tag hs _ _ hy ho ih =>
    obtain ⟨_,h⟩ := ih
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach h.body hy ho⟩

theorem Branch.data (h : Branch g k a d A e y) :
    isOT (psi a y z) = true ∧ cof y = .big (natT k) ∧ Tail (natT k) y := by
  induction h with
  | @peak s d he =>
    subst k
    exact ⟨Climb.node_ot _ _,spike_cof s,.inr ⟨wT,node (s+1) z,rfl,by simp [node],
      not_succ_of_cof_big (leaf_cof _)⟩⟩
  | @leaf a x b d L _ hf =>
    refine ⟨hf.leaf ▸ hf.parent,?_,.inl ?_⟩
    · rw [cof_app _ (show node k z ≠ z by simp [node]),leaf_cof]
    rw [last_app _ (show node k z ≠ z by simp [node]),node,idx_succ];rfl
  | @up _ _ _ y _ _ _ _ _ _ _ hl hf ih =>
    obtain ⟨_,hc,ht⟩ := ih
    have hn := show y ≠ z from fun e => by rw [e] at hc; contradiction
    exact ⟨hf.parent,cof_step hf.child (cof_psi_pass hn hc hl),
      hf.tail ht hn (not_succ_of_cof_big hc)⟩


  | @tag s d e S A y hs h hk hcap ho ih =>
    obtain ⟨ht,hc,_⟩ := ih
    obtain ⟨_,hr⟩ := h.full
    have hb := hs.more (hr.body.move 0) hcap ho
    have hh := hb.toPacket.node
    rw [Mountain.weight_snoc] at hh
    have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
    refine ⟨hh,?_,.inr ⟨wT,y,?_,hn,not_succ_of_cof_big hc⟩⟩
    · rw [cof_app _ (by simp [upper])]
      exact cof_psi_pass hn hc (nat_lt k)
    rw [last_app _ (by simp [upper])];rfl

theorem Branch.drop (h : Branch g k a d A e y) (ha : isOT a = true) :
    ∃ x v, Run g a d A x v ∧ isOT (psi a v z) = true ∧ Lhd z v y ∧
      Shape a y v ∧ v ≤ fs y z ∧ (Mass v → ¬ Mass y → y = app v (node k z)) := by
  induction h with
  | @peak s d he =>
    subst k
    have ho := (Bundle.nil (g := g) (r := s)).more (Run.sky (d := 0)).body
      (z_lt_psi _ _ _) (by decide)
    exact ⟨_,_,empty_tag _ _ _,ho.toPacket.node,lhd_psi _ (lhd_zero (by simp [Om])),
      ⟨z,wT,Om (idx (s+1)),Lift.W,rfl,rfl,.inr (.inl ⟨z,rfl⟩)⟩,(spike_fs s z).symm.le,
      fun _ h => (h (spike_mass _)).elim⟩
  | @leaf a x b d L hp hf =>
    have ho := hf.parent
    rw [hf.leaf] at ho
    have hn : node k z ≠ z := by simp [node]
    refine ⟨x,b,hp,ot_prefix ho,?_,⟨b,idx k,z,z,rfl,by simp,.inl rfl⟩,?_,fun _ _ => rfl⟩
    · simpa using lhd_app b (lhd_zero (η := z) hn)
    rw [fs_app _ hn,leaf_fs,app_z_right]
  | @up a x b y d e r L R hp hr hl hf ih =>
    obtain ⟨w,v,hw,ho,hh,hs,hv,he⟩ := ih (isOT_natT _)
    obtain ⟨hf',h',hs',hb⟩ := Edge.drop hf ha ho hh hs he hl hr.data.2.1 hr.data.2.2 hv
    exact ⟨_,_,hp.attach hw hf',hf'.parent,h',hs',hb,fun hz => (hf'.not_mark hz).elim⟩
  | @tag s d e S A y hs h hk hcap ho ih =>
    obtain ⟨_,v,hv,ht,hl,_,hb,_⟩ := ih (by decide)
    have hx : isOT (app (weight S) (upper v)) = true := by
      apply isOT_app_of hs.ot ht
      intro q hq
      exact (upper_mono hl.1).le.trans (summand_ge_of_app ho hq)
    have ho' := (hs.more (hv.body.move 0) (hl.1.trans hcap) hx).toPacket.node
    rw [Mountain.weight_snoc] at ho'
    refine ⟨_,_,hs.attach hv.body (hl.1.trans hcap) hx,ho',lhd_app _ (lhd_psi _ hl),
      ⟨_,_,_,_,rfl,rfl,.inr (.inl ⟨v,rfl⟩)⟩,?_,?_⟩
    · have hc := h.data.2.1
      have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
      rw [fs_app _ (by simp [upper]),upper,upper,fs_psi_pass hn hc (nat_lt k)]
      exact app_le_app_left _ (upper_mono.monotone hb)
    intro _ hn
    obtain ⟨_,hr⟩ := h.full
    exact (hn ((hs.more (hr.body.move 0) hcap ho).mass (by simp) |>
      fun hh => by rw [Mountain.weight_snoc] at hh;exact hh)).elim

/-- An entire copy beginning at the row-one parent. -/

def Piece (g : T) (k d : Nat) (M : Mat) (v : T) : Prop :=
  ∃ L x, M = (d,k+1,0)::L ∧ Run g (idx k) (d+1) L x v ∧ isOT (node k v) = true

theorem Piece.ot (h : Piece g k d M v) : isOT (node k v) = true := by
  obtain ⟨_,_,_,_,ho⟩ := h; exact ho

theorem below_cap (ho : isOT (node k (upper (node k v))) = true) :
    node k v < cap k := by
  have hl : v < upper (node k v) := by
    apply comps_lt ho
    rw [upper,comps,if_neg (show ¬ lt wT (idx k) = true from (idx_lt k).asymm)]
    simp [node,comps,show lt (idx k) (idx k) = false from Bool.eq_false_iff.mpr (lt_irrefl' _)]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl.trans (upper_mono (Normal.leaf_lt _ _))⟩)

theorem Branch.fill (h : Branch g (k+1) a d A e y) (ha : idx k ≤ a) (hg : Piece g k e M v)
    (hp : isOT (psi a (fs y (node k v)) z) = true) :
    ∃ x, Run g a d (A ++ M) x (fs y (node k v)) := by
  have hv : Valid (node (k+1) z) (node k v) := by
    refine ⟨hg.ot,?_⟩
    rw [leaf_cof]; simpa only [node,← idx_succ] using Normal.leaf_lt k v
  induction h with
  | @peak s d he =>
    obtain rfl := Nat.succ.inj he
    rw [spike_fs] at hp ⊢
    have hd := below_cap hp
    obtain ⟨R,w,rfl,hr,ht⟩ := hg
    have he : feed wT z k v = node k v :=
      step_append ht ht (fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim)
    have hf : Edge wT z z k v :=
      ⟨fun _ h => ((idx_lt k).not_gt h).elim,.inl ⟨ht,by rw [he];exact isOT_arg hp,
        ht,ht,fun h => (h rfl).elim,fun _ _ _ h => (idx_ne _ h.symm).elim⟩⟩
    have hu := (Run.sky (d := d+1)).attach hr hf
    rw [he] at hu
    exact ⟨_,Bundle.nil.attach hu.body hd (isOT_arg hp)⟩
  | @tag s d e S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (nat_lt _)] at hp ⊢
    have ht := isOT_app_right (isOT_arg hp)
    obtain ⟨_,hr⟩ := ih (idx_lt k).le hg ht
    have hh : Valid y (node k v) := by
      unfold Valid at hv ⊢;rw [hc];rw [leaf_cof] at hv;exact hv
    have hl := (fs_ot_lt (isOT_arg h.data.1) hh).2
    rw [List.append_assoc,List.cons_append]
    exact ⟨_,hs.attach hr.body (hl.trans hcap) (isOT_arg hp)⟩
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
  | @tag s d e S A y hs h hk hcap ho ih =>
    have hc := h.data.2.1
    have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
    rw [fs_app _ (by simp [upper]),upper,fs_psi_pass hy hc (by decide)] at hp ⊢
    have ht' := isOT_arg hp
    have hh := ih (isOT_app_right ht')
    rw [List.append_assoc,List.cons_append]
    have hl := (fs_ot_lt (isOT_arg h.data.1) (η := v)
      ⟨ht.data.2.2.ot,by rw [hc];exact val_lt_Om1 (Tower.val ht)⟩).2
    exact (hs.attach hh (hl.trans hcap) ht').body

#print axioms Branch.fill_zero
#print axioms Branch.drop
#print axioms Branch.fill
end Ytosk.Inverse.Deep
