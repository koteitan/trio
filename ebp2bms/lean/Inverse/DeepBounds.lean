import Inverse.DeepRun

/-! # The bound for a marker depends on the index of the enclosing node -/
namespace Ytosk.Inverse.Deep
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Normal (Frame feed block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Climb (spike)
open Nested (app_lt upper_mono)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

theorem one_le (s : Nat) : one ≤ idx s := Strip.mono.monotone (by omega : 1 ≤ s+1)

theorem ground_lt (ht : Tree M x) (s : Nat) : x < cap s :=
  (val_lt_Om1 (Tower.val ht)).trans_le ((le_psi_sub (one_le s)).trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)).le)

theorem SafeChild (hy : y < spike s) (ho : isOT (node s y) = true) :
    ∀ q ∈ comps (idx s) (node s y), q < upper (node s y) := by
  have hx : y < upper (node s y) := by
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
        have he : j = idx s := by
          have hl : j < idx (s+1) := (lt_om_iff.mp ht).resolve_left (by simp)
          have hh : idx s ≤ j := le_of_not_gt (fun h => hg.not_gt (psi_lt_psi_z_iff.mpr (.inl h)))
          rw [Normal.idx_succ] at hl
          exact hh.eq_or_lt.resolve_right (fun h => hl.not_ge (succ_le_of_lt h)) |>.symm
        subst j
        have hh : a < psi wT (psi (idx s) a c) v := by
          apply comps_lt ho
          rw [comps,if_neg (show ¬ lt wT (idx s) = true from (idx_lt s).asymm)]
          simp [comps,show lt (idx s) (idx s) = false from Bool.eq_false_iff.mpr (lt_irrefl' _)]
        exact hg.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩))
  intro q hq
  rw [node,comps,if_neg (show ¬ lt (idx s) (idx s) = true from lt_irrefl' _)] at hq
  simp only [comps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|hq|hq
  · exact hx
  · exact (comps_lt ho _ hq).trans hx
  rw [comps_natT _ _ (comps_mono (z_le _) hq)]
  exact z_lt_psi _ _ _

theorem sky_eq (h : Edge wT x b r y) : feed wT b r y = app b (node r y) :=
  step_append h.child (h.cases.resolve_right (fun hh => (idx_lt _).not_gt hh.2.1)).ordered
    fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim

def Safe (s : Nat) (x : T) := ∀ q ∈ comps (idx s) x, q < upper x

theorem Safe.ground (ht : Tree M x) : Safe s x := by
  unfold Safe
  rw [comps_nil_of_lt_Om ht.data.2.2.ot ((val_lt_Om1 (Tower.val ht)).trans_le (le_psi_sub (one_le s)))]
  simp

theorem Safe.add (hx : Safe s x) (hy : Safe s y) (ho : isOT (app x y) = true) : Safe s (app x y) := by
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (hx _ hq).trans_le (upper_mono.monotone (le_app_self _ _))
  refine (hy _ hq).trans_le (upper_mono.monotone ?_)
  by_cases hn : x = z
  · rw [hn];exact le_rfl
  exact (lt_app_right ho hn).le

theorem pieces_lt (hl : app x y < cap s) (ho : isOT (app x y) = true) :
    x < cap s ∧ y < cap s := by
  refine ⟨(le_app_self _ _).trans_lt hl,?_⟩
  by_cases hn : x = z
  · subst x;exact hl
  exact (lt_app_right ho hn).trans hl

theorem cap_le (h : node r y < cap s) : r ≤ s := by
  have ht := psi_lt_om_iff.mp (h.trans (cap_lt s))
  by_contra! he
  exact ht.not_ge (Strip.mono.monotone (by omega : s+2 ≤ r+1))

theorem Run.safe (h : Run g a d L x b) (ha : a = wT) :
    x = b ∧ (b < cap s → Safe s b) := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | peak | mark => exact (idx_ne _ ha).elim
  | root | first => contradiction
  | sky => exact ⟨rfl,fun _ => by simp [Safe,comps]⟩
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht _ hf ih _ =>
    subst a
    obtain ⟨rfl,hx⟩ := ih rfl
    rw [sky_eq hf]
    refine ⟨rfl,fun hl => ?_⟩
    obtain ⟨h1,h2⟩ := pieces_lt hl hf.raw
    apply (hx h1).add _ hf.raw
    rcases (cap_le h2).eq_or_lt with rfl|he
    · exact SafeChild ((psi_lt_psi_z_iff.mp h2).resolve_left (lt_irrefl _)).2 hf.child
    unfold Safe
    rw [comps_nil_of_lt_Om hf.child (psi_lt_om_iff.mpr (show idx r < idx s from Strip.mono (Nat.succ_lt_succ he)))]
    simp

theorem ground_small (ht : Tree M x) : Small d (s+2) (liftBy d M) := by
  intro j hj he
  rw [Groups.lift_length] at hj
  rw [lift_entry _ hj] at he
  have hs := Tower.inv ht
  have h1 := hs.r01 j (by omega)
  have h2 := hs.r12 j h1
  have he' : col (liftBy d M) j = (entry M 0 j+d,entry M 1 j,entry M 2 j) := by
    simp [col,entry,lift_shift,TRIO.shiftr01,List.getD_eq_getElem?_getD,hj]
  rw [e1_of_col he',e2_of_col he',h1,h2];exact ⟨by omega,rfl⟩

theorem small_append (hl : Small d (s+2) L) (hr : Small d (s+2) R) : Small d (s+2) (L++R) := by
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

theorem Run.small (h : Run g a d L x b) (ha : a = wT) (hb : b < cap s) : Small d (s+2) L := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => intro j hj;contradiction
  | mk => trivial
  | first => contradiction
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih _ =>
    subst a
    obtain ⟨rfl,_⟩ := Run.safe (s := s) (by assumption : Run g wT d L x b) rfl
    rw [sky_eq hf] at hb
    obtain ⟨h1,h2⟩ := pieces_lt hb hf.raw
    apply small_append (ih rfl h1)
    rintro (_|j) hj he
    · exact ⟨show r+1 < s+2 by have := cap_le h2;omega,rfl⟩
    change entry (R ++ liftBy (d+1) M) 0 j = d at he
    have hv := (hr.read.1 (ground ht _) ho).floor (Nat.lt_of_succ_lt_succ hj)
    rw [he] at hv;omega

theorem Raw.sky_read (hv : Raw g d wT M x) : Reading d M x := by
  generalize he : wT = a at hv
  cases hv with
  | root => contradiction
  | sky h => exact h
  | nil | peak | mark => exact (idx_ne _ he.symm).elim


theorem Body.read (h : Body g wT d M y) (hy : y < cap s) : Reading d M y ∧ Small d (s+2) M ∧ Safe s y := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe (s := s) rfl
    have hl := (pieces_lt hy ho).1
    exact ⟨(hr.read.1 (ground ht _) ho).sky_read,small_append (hr.small rfl hl) (ground_small ht),
      (hx hl).add (.ground ht) ho⟩

theorem bundle (hc : ∀ m ∈ S, Body g wT 0 m.1 m.2)
    (hs : ∀ m ∈ S, m.2 < cap r) (ho : isOT (weight S) = true) : Bundle g r S :=
  ⟨⟨ho,fun d m hm => by
    have h := ((hc m hm).lift d).read (hs m hm)
    exact ⟨h.1,h.2.1⟩,hs,fun m hm => ((hc m hm).read (hs m hm)).2.2⟩,hc⟩

theorem Bundle.more (h : Bundle g r S) (ht : Body g wT 0 M x) (hl : x < cap r)
    (ho : isOT (app (weight S) (upper x)) = true) : Bundle g r (S++[(M,x)]) := by
  refine bundle ?_ ?_ (by rw [Mountain.weight_snoc];exact ho)
  · intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · exact h.carry m hm
    rw [List.mem_singleton.mp hm];exact ht
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact h.small m hm
  rw [List.mem_singleton.mp hm];exact hl

theorem Bundle.attach (h : Bundle g r S) (ht : Body g wT (d+1) M x)
    (hl : x < cap r) (ho : isOT (app (weight S) (upper x)) = true) :
    Run g (idx r) d (row d (r+1) S ++ (d,r+2,1)::M)
      (app (weight S) (upper x)) (app (weight S) (upper x)) := by
  have hh := (h.more (ht.move 0) hl ho).run (d := d)
  rw [Mountain.row_snoc,Mountain.weight_snoc,box,shift_back ht.floor] at hh
  exact hh

#print axioms Bundle.attach
end Ytosk.Inverse.Deep
