import Inverse.Construction

/-! # Attaching a forest below a (110) column -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft
open Groups (slice liftBy slice_row slice_length)
open Stack (Tree Roots)
variable {P M : Mat} {x b : T} {i j n : Nat} {ρ : Valn}

def put (P M : Mat) := slice 1 (diag P) M
def block (M : Mat) := (1,1,0) :: TRIO.shiftr01 2 0 M
def part (x : T) := psi one x z
def val (b x : T) := psi z (app b (part x)) z

theorem form (P M : Mat) : put P M = P ++ block M := by
  rw [put,Groups.slice_shift,diag,List.append_assoc]; rfl

theorem len (P M : Mat) : (put P M).length = P.length+1+M.length := by
  rw [put,slice_length,diag_len]

theorem start (P M : Mat) : col (put P M) P.length = (1,1,0) := by
  rw [form]; exact Blocks.col_right P (block M) 0

theorem row (P : Mat) (hi : i < M.length) :
    entry (put P M) 0 (P.length+1+i) = entry M 0 i + 2 := by
  rw [← diag_len]; exact slice_row 1 _ hi

theorem atomic (ha : Atomic P) : Atomic (put P M) :=
  Graft.atomic (diag_atomic ha)

theorem parent (ha : Atomic P) (h : SInvX (put P M)) :
    par (put P M) 0 P.length = some 0 ∧ par (put P M) 1 P.length = some 0 := by
  have h0 := h.e00
  have h1 := h.r01 _ h0
  have hp : par (put P M) 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col (start P M),h0]
    exact ⟨List.length_pos_iff.mpr ha.1,by decide,fun j hj h' =>
      (atomic (M := M) ha).2 _ hj (by rw [len]; omega)⟩
  exact ⟨hp,by rw [par,hp,climb,if_pos (by rw [h1,e1_of_col (start P M)]; decide)]⟩

theorem upgrade (ha : Atomic P) (hi : SInvX (put P M)) :
    upg (put P M) P.length = none := by
  have hp := parent ha hi
  rw [upg]
  split
  · rfl
  next h =>
    rw [hp.2]
    have hh : 0 < M.length := by rw [len] at h; omega
    have h0 (r : Nat) : par (put P M) r 0 = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro c hc; have := par_lt _ _ _ _ hc; omega
    have hc : col (put P M) (P.length+1) ≠
        (entry (put P M) 0 0 + 1, entry (put P M) 1 P.length, entry (put P M) 2 0 + 1) := by
      intro he
      have hx := e0_of_col he
      rw [hi.e00,row _ hh] at hx; omega
    simp [hc,hp.1,climb,h0,climb_none]

theorem boundary (ha : Atomic P) (hi : SInvX (put P M)) (hm : SInvX M) :
    Boundary (put P M) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  refine ⟨hp,by rw [len]; omega,previous hp (e0_of_col (start P M))
    (e2_of_col (start P M)),?_,?_⟩
  · intro j c hj hl hu
    rcases hj.eq_or_lt with rfl|hj
    · rw [upgrade ha hi] at hu; contradiction
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.succ_eq_add_one,← diag_len] at hu hl
    have hh : j < (liftBy 1 M).length := glength.mp hl
    change upg (graft (diag P) (liftBy 1 M)) (ix (diag P) j) = some c at hu
    rw [Markers.Shift.upgrade (Groups.weak _ hm) hh] at hu
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hu
    rw [ix,diag_len]; omega
  intro j i hj hh he
  rcases hj.eq_or_lt with rfl|hj
  · rw [(parent ha hi).1] at he
    exact .inl (Option.some.inj he).symm
  right
  by_contra! h
  have hu := ((par0_spec _).mp he).2.2 P.length h hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [len] at hh
  rw [e0_of_col (start P M),row _ (by omega)] at hu; omega


theorem root_kids (ha : Atomic P) (hi : SInvX (put P M)) :
    children (put P M) 0 = children P 0 ++ [P.length] := by
  have hp := List.length_pos_iff.mpr ha.1
  apply children_eq_of (List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
    fun a h b hb => (List.mem_singleton.mp hb).symm ▸ (mem_children h).2⟩)
  intro j
  rw [List.mem_append,List.mem_singleton,mem_children_iff]
  have hl := len P M
  rcases lt_trichotomy j P.length with hj|rfl|hj
  · rw [← par_take _ _ _ hj,form,List.take_left]
    simp [hj,hj.ne]; omega
  · simp [(parent ha hi).1,show P.length < (put P M).length by omega]
  · simp only [not_lt_of_ge hj.le,false_and,hj.ne',or_self,iff_false]
    rintro ⟨h,e⟩
    have hh := ((par0_spec _).mp e).2.2 P.length hp hj
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [e0_of_col (start P M),row _ (by omega)] at hh; omega

theorem leaves (P : Mat) (hs : SInvX M) :
    children (put P M) P.length = (roots M).map (P.length+1 + ·) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · exact List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)
  intro j
  rw [List.mem_map]
  constructor
  · intro hj
    obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
    obtain ⟨hh,_,hb⟩ := (par0_spec _).mp hp
    rw [len] at hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
    have hj' : j < M.length := by omega
    have he : entry M 0 j = 0 := by
      by_cases hz : j = 0
      · rw [hz,hs.e00]
      have hv := hb (P.length+1+0) (by omega) (by omega)
      rw [row _ hj',row _ (by omega),hs.e00] at hv; omega
    exact ⟨j,mem_roots.mpr ⟨hj',by rw [col_eq_entries,he,hs.r01 j he,hs.r12 j (hs.r01 j he)]⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,he⟩ := mem_roots.mp hj
  refine mem_children_iff.mpr ⟨by rw [len]; omega,(par0_spec _).mpr ⟨by omega,?_,?_⟩⟩
  · rw [row _ hl,e0_of_col he,e0_of_col (start P M)]; omega
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [row _ hl,e0_of_col he,row _ (by omega)]; omega

theorem value (ht : Tree M x) (hc : Cons (put P M) ρ) :
    sumN ((children (put P M) P.length).map (cnt (put P M) ρ P.length)) = x := by
  have hm := Tower.inv ht
  have hv : Cons (liftBy 1 M) (Graft.inside (diag P) ρ) :=
    Groups.restrict (Groups.weak 1 hm) (fun i _ hi => hc i hi)
  have he := Continuity.root_sum ht (Groups.revert_lift hm hv)
  rw [leaves P hm,List.map_map]
  apply Eq.trans _ he
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨hl,hj'⟩ := mem_roots.mp hj
  have h2 : entry (put P M) 2 (P.length+1+j) = 0 := by
    rw [← diag_len]
    change entry (graft (diag P) (liftBy 1 M)) 2 (ix (diag P) j) = _
    rw [p2 (by rw [Groups.lift_length]; exact hl)]
    simpa [ix,liftBy] using (p2 (P := []) hl).trans (e2_of_col hj')
  simp only [Function.comp_apply,Lift.clean h2,Graft.inside,ix,diag_len]


def Large (P : Mat) (x : T) := ∀ q ∈ summands (Snoc.arg P), part x ≤ q

theorem part_le (x : T) : Om one ≤ part x := by
  cases x with
  | z => exact le_rfl
  | psi => exact (psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))).le

theorem part_ot (hx : isOT x = true) (hl : x < Om one) : isOT (part x) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_one,hx,rfl,z_le _,?_⟩
  rw [comps_nil_of_lt_Om hx hl]; simp

theorem part_term (hc : Cons (put P M) ρ) (ha : Atomic P)
    (hi : SInvX (put P M)) (ht : Tree M x) : cnt (put P M) ρ 0 P.length = part x := by
  have hl := len P M
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (put P M).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  rw [vRhs,e1_of_col (start P M),e2_of_col (start P M),if_neg (by decide),if_pos rfl,
    (parent ha hi).2,vOpt,hroot,upgrade ha hi] at hv
  have hv' : ρ.v P.length = one := hv
  rw [Lift.clean (e2_of_col (start P M)),ho,oRhs,hv',value ht hc]
  exact sf_ot (part_ot ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)))

theorem raw (s : Graft.Seed P b) (h : Large P x) (ht : Tree M x)
    (hs : Std (put P M)) (hn : put P M ≠ SRO) :
    Snoc.arg (put P M) = app (Snoc.arg P) (part x) := by
  have hi := (sInvX_std' hs).resolve_left hn
  have he := prefix_terms (boundary s.atomic hi (Tower.inv ht))
    (show (put P M).take P.length = P by rw [form,List.take_left]) hs hn s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [root_kids s.atomic hi,List.map_append,he,List.map_singleton,
    part_term (consistent hs hn) s.atomic hi ht]
  exact fold (isOT_app_of s.argOT (part_ot ht.data.2.2.ot (val_lt_Om1 (Tower.val ht))) h)

theorem val_ot (s : Graft.Seed P b) (h : Large P x) (hx : isOT x = true)
    (hl : x < Om one) (hg : x < val b x) : isOT (val b x) = true := by
  have hh : ∀ q ∈ summands b, part x ≤ q := by
    rw [← s.normal]
    exact spArg_summands_ge ⟨one,x,rfl⟩ _ _ s.argOT h (by simp [summands])
  have ho := s.tree.data.2.2.ot
  have h1 := isOT_app_of (isOT_arg ho) (part_ot hx hl) hh
  have h2 : x < app b (part x) := by
    apply lt_of_lt_of_le hl
    cases b with
    | z => exact part_le _
    | psi a y c =>
      exact le_trans ((part_le _).trans (hh _ List.mem_cons_self))
        (head_le_self (app (psi a y c) (part x)))
  refine isOT_psi_iff.mpr ⟨rfl,h1,rfl,z_le _,?_⟩
  intro g ht
  rw [comps_app] at ht
  rcases List.mem_append.mp ht with ht|ht
  · exact lt_of_lt_of_le (comps_lt ho g ht) (le_app_self _ _)
  have hm : g = x ∨ g ∈ comps z x ∨ g = z := by
    simpa [part,comps,one,lt] using ht
  rcases hm with rfl|hm|rfl
  · exact h2
  · cases x with
    | z => contradiction
    | psi a d c =>
      have hle := lt_of_le_of_lt (head_le_self _) hg
      change psi a d z < psi z (app b _) z at hle
      rcases psi_lt_psi.mp hle with h0 | ⟨rfl,h0⟩ | ⟨_,_,h0⟩
      · exact (not_lt_z _ h0).elim
      · exact (comps_tail_le hx (le_refl (psi z d z)) g hm).trans_lt h0
      · exact (not_lt_z _ h0).elim
  exact (z_le _).trans_lt h2

theorem roots (s : Graft.Seed P b) (h : Large P x) (ht : Tree M x) (hg : x < val b x)
    (hs : Std (put P M)) (hn : put P M ≠ SRO) : Roots (put P M) (val b x) := by
  have ho := part_ot ht.data.2.2.ot (val_lt_Om1 (Tower.val ht))
  have hx : isOT (Snoc.arg (put P M)) = true := by
    rw [raw s h ht hs hn]; exact isOT_app_of s.argOT ho h
  have ha := atomic (M := M) s.atomic
  have hv := Snoc.root_formula ha hs hn hx
  have hy := val_ot s h ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)) hg
  rw [raw s h ht hs hn,spArg_app,s.normal,← sp_eq_spArg,sp_fold _ _ hy] at hv
  unfold val
  rw [← hv]
  exact Forest.atom (consistent hs hn) ha hs hn (by rw [hv]; exact hy)

#print axioms roots
end Ytosk.Inverse.Low
