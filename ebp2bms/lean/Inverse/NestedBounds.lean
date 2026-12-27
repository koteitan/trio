import Inverse.NestedRun

/-! # Bounds on the arguments and components of nested markers -/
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
open Alternating (apex)

theorem app_lt {c p : T} (hx : x < psi c p z) (hy : y < psi c p z) :
    app x y < psi c p z :=
  app_lt_of_lt hx (fun q hq => by rw [List.mem_singleton.mp hq];exact (head_le_self _).trans_lt hy)

theorem below (r : Nat) (y : T) : node r y < apex :=
  (Normal.small_node r y).trans (by decide)

theorem edge_bound (h : Edge a x b r y) (hb : b < apex) (hy : y < apex) :
    feed a b r y < apex := by
  have hf (t : T) (hh : Frame a x t r y) (ht : t < apex) : feed a t r y < apex := by
    by_cases hz : t = z
    · subst t
      rw [feed,step_first hh.child]
      split
      · refine app_lt ?_ ?_
        · exact (le_app_self _ _).trans_lt ((hiP_loP (idx r) y).trans_lt hy)
        split
        · exact z_lt_psi _ _ _
        exact below r _
      exact below r _
    rw [hh.append (.inl hz)]
    exact app_lt ht (below _ _)
  rcases h.cases with hh|⟨_,hl,hv,hh⟩
  · exact hf _ hh hb
  rw [Mountain.reset hl (above hv)];exact hf _ hh (by decide)

theorem Packet.bound (h : Packet S) : weight S < apex := by
  have hh := h.small
  clear h
  induction S with
  | nil => exact z_lt_psi _ _ _
  | cons m S ih =>
    rw [weight]
    exact app_lt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh m List.mem_cons_self⟩))
      (ih fun _ hm => hh _ (List.mem_cons_of_mem _ hm))

theorem Run.bound (h : Run g a d L x b) (ha : a ≠ z) : b < apex := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | sky => exact z_lt_psi _ _ _
  | root => contradiction
  | mark hh _ _ => exact hh.bound
  | mk => trivial
  | first => contradiction
  | snoc _ _ ht _ hf ih ih' =>
    exact edge_bound hf (ih ha) (app_lt (ih' (by simp [idx,natT])) ((Normal.tree_small ht).trans (by decide)))

structure Safe (x : T) : Prop where
  small : x < Om two
  closed : ∀ q ∈ comps one x, q < upper x

theorem Safe.empty : Safe z := ⟨by decide,by simp [comps]⟩

theorem Safe.ground (ht : Tree M x) : Safe x := by
  have hv := val_lt_Om1 (Tower.val ht)
  refine ⟨hv.trans (by decide),?_⟩
  rw [comps_nil_of_lt_Om ht.data.2.2.ot hv]
  simp

theorem upper_mono : StrictMono upper := fun _ _ hl => psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)

theorem Safe.add (hx : Safe x) (hy : Safe y) (ho : isOT (app x y) = true) : Safe (app x y) := by
  refine ⟨app_lt hx.small hy.small,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (hx.closed _ hq).trans_le (upper_mono.monotone (le_app_self _ _))
  refine (hy.closed _ hq).trans_le (upper_mono.monotone ?_)
  by_cases hn : x = z
  · rw [hn];exact le_rfl
  exact (lt_app_right ho hn).le

theorem Safe.child (hy : y < apex) (ho : isOT (node 0 y) = true) : Safe (node 0 y) := by
  change isOT (psi one y z) = true at ho
  change Safe (psi one y z)
  have hx : y < upper (psi one y z) := by
    cases y with
    | z => exact z_lt_psi _ _ _
    | psi m t v =>
      rcases psi_lt_psi_z_iff.mp hy with hm|⟨rfl,ht⟩
      · exact psi_lt_psi_z_iff.mpr (.inl hm)
      refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)
      by_contra! hg
      cases t with
      | z => exact hg.not_gt (z_lt_psi _ _ _)
      | psi j a c =>
        have he : j = one := by
          have hl : j < two := (lt_om_iff.mp ht).resolve_left (by simp)
          have hh : one ≤ j := le_of_not_gt (fun h => hg.not_gt (psi_lt_psi_z_iff.mpr (.inl h)))
          exact hh.eq_or_lt.resolve_right (fun h => hl.not_ge (succ_le_of_lt h)) |>.symm
        subst j
        have hh : a < psi wT (psi one a c) v := by
          apply comps_lt ho
          simp [comps,show lt wT one = false by decide,show lt one one = false by decide]
        exact hg.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩))
  refine ⟨psi_lt_om_iff.mpr (by decide),?_⟩
  intro q hq
  simp [comps,show lt one one = false by decide,show comps one one = [] by decide] at hq
  rcases hq with rfl|hq
  · exact hx
  exact (comps_lt ho _ hq).trans hx

theorem Run.safe (h : Run g a d L x b) (ha : a = wT) : x = b ∧ Safe b := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => exact ⟨rfl,.empty⟩
  | mk => trivial
  | first => contradiction
  | @snoc a x b w u v r d L R M _ hr ht _ hf ih _ =>
    obtain rfl := hf.sky ha
    subst a
    obtain ⟨rfl,hx⟩ := ih rfl
    have he : feed wT x 0 (app u v) = app x (node 0 (app u v)) :=
      step_append hf.child hf.raw fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim
    rw [he]
    exact ⟨rfl,hx.add (.child (app_lt (hr.bound (by decide)) ((Normal.tree_small ht).trans (by decide))) hf.child) hf.raw⟩

theorem Body.safe (h : Body g wT d M y) : Safe y := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe rfl
    exact hx.add (.ground ht) ho


theorem ground_small (ht : Tree M x) : Small d (liftBy d M) := by
  intro j hj he
  rw [Groups.lift_length] at hj
  rw [lift_entry _ hj] at he
  have hs := Tower.inv ht
  have h1 := hs.r01 j (by omega)
  have h2 := hs.r12 j h1
  have he' : col (liftBy d M) j = (entry M 0 j+d,entry M 1 j,entry M 2 j) := by
    simp [col,entry,lift_shift,TRIO.shiftr01,List.getD_eq_getElem?_getD,hj]
  rw [e1_of_col he',e2_of_col he',h1,h2];decide

theorem small_append (hl : Small d L) (hr : Small d R) : Small d (L++R) := by
  intro j hj he
  by_cases hh : j < L.length
  · rw [← entry_take _ _ hh,List.take_left] at he
    rw [← entry_take _ 1 hh,← entry_take _ 2 hh,List.take_left]
    exact hl _ hh he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
  rw [List.length_append] at hj
  have ht := Blocks.col_right L R j
  rw [e1_of_col ht,e2_of_col ht]
  exact hr _ (by omega) ((e0_of_col ht).symm.trans he)

theorem Run.small (h : Run g a d L x b) (ha : a = wT) : Small d L := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => intro j hj;contradiction
  | mk => trivial
  | first => contradiction
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih _ =>
    obtain rfl := hf.sky ha
    apply small_append (ih ha)
    rintro (_|j) hj he
    · exact ⟨le_rfl,rfl⟩
    change entry (R ++ liftBy (d+1) M) 0 j = d at he
    have hv := (hr.read.1 (ground ht _) ho).floor (Nat.lt_of_succ_lt_succ hj)
    rw [he] at hv;omega

theorem Raw.sky_read (hv : Raw g d wT M x) : Reading d M x := by
  generalize he : wT = a at hv
  cases hv with
  | root => contradiction
  | sky h => exact h
  | nil | mark => exact (idx_ne _ he.symm).elim

theorem Body.read (h : Body g wT d M y) : Reading d M y ∧ Small d M := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe rfl
    refine ⟨?_,small_append (hr.small rfl) (ground_small ht)⟩
    have hv := hr.read.1 (ground ht _) ho
    exact hv.sky_read

theorem bundle (hc : ∀ m ∈ S, Body g wT 0 m.1 m.2) (ho : isOT (weight S) = true) : Bundle g S :=
  ⟨⟨ho,fun d m hm => ((hc m hm).lift d).read,fun m hm => (hc m hm).safe.small,
    fun m hm => (hc m hm).safe.closed⟩,hc⟩

theorem Bundle.more (h : Bundle g S) (ht : Body g wT 0 M x)
    (ho : isOT (app (weight S) (upper x)) = true) : Bundle g (S++[(M,x)]) := by
  refine bundle ?_ (by rw [Mountain.weight_snoc];exact ho)
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact h.carry m hm
  rw [List.mem_singleton.mp hm];exact ht

theorem Bundle.attach (h : Bundle g S) (ht : Body g wT (d+1) M x)
    (ho : isOT (app (weight S) (upper x)) = true) (r : Nat) :
    Run g (idx r) d (row d (r+1) S ++ (d,r+2,1)::M)
      (app (weight S) (upper x)) (app (weight S) (upper x)) := by
  have hh := (h.more (ht.move 0) ho).run (r := r) (d := d)
  rw [Mountain.row_snoc,Mountain.weight_snoc,box,shift_back ht.floor] at hh
  exact hh

#print axioms Bundle.attach
end Ytosk.Inverse.Nested
