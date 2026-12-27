import Inverse.Window

/-! # The value at the root of a forest of psi_1 terms -/
namespace Ytosk.Inverse.Woods
open T Relation Forest Graft
open Stack (Tree Roots)
open Principal (standard)
variable {P M N : Mat} {x y b : T}

theorem split_children (P M : Mat) :
    children (P ++ M) 0 = children P 0 ++ list (P++M) 0 P.length (P.length+M.length) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · refine List.pairwise_append.mpr ⟨children_sorted _ _,sorted ..,?_⟩
    intro j hj i hi
    exact (mem_children hj).2.trans_le (mem.mp hi).2.1
  intro j
  rw [mem_children_iff,List.mem_append,mem_children_iff,mem,List.length_append]
  by_cases hl : j < P.length
  · rw [← par_take _ _ _ hl,List.take_left]; simp [hl,show j < P.length+M.length by omega]
  simp [hl,Nat.le_of_not_gt hl]; tauto

theorem protect (ha : Atomic P) (h : Word 1 M x) (hs : SInvX (P++M))
    (hm : M ≠ []) (hh : Groups.Protected (P++M) P.length) : Boundary (P++M) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  have ht : col (P++M) P.length = col M 0 := Blocks.col_right _ _ 0
  have he := h.head hm
  have h0 := (e0_of_col ht).trans he.1
  refine ⟨hp,by simp,previous hp h0 ((e2_of_col ht).trans he.2),hh,?_⟩
  intro j i hj hl hq
  by_cases hi : i = 0
  · exact .inl hi
  right
  by_contra! h'
  have ht' : 0 < entry (P++M) 0 i := (h.atomic ha).2 i (Nat.pos_of_ne_zero hi)
    ((h'.trans_le hj).trans hl)
  have h1 := hs.r0p _ _ hq
  rcases hj.eq_or_lt with rfl|hj
  · omega
  have := ((par0_spec _).mp hq).2.2 P.length h' hj; omega

theorem raw (s : Graft.Seed P b) (he : Snoc.arg P = b) (hw : Word 1 M x)
    (hs : standard (P++M)) (ho : isOT (psi z (app b x) z) = true) :
    Snoc.arg (P++M) = app b x := by
  by_cases hm : M = []
  · subst M
    have hz : x = z := by
      generalize hh : ([] : Mat) = R at hw
      cases hw with
      | ground ht =>
        have he' := congrArg List.length hh
        rw [Groups.lift_length,List.length_nil] at he'
        rw [← ht.eval,List.length_eq_zero_iff.mp he'.symm]; rfl
      | cons => contradiction
    rw [List.append_nil,hz,app_z_right,he]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv : Window (P++M) 1 P.length M :=
    ⟨by simp,by simp,fun h => by simp at h⟩
  have ha := Seat.start hi s.atomic List.take_left
  obtain ⟨hsuf,hp⟩ := read hw hv ha hi (consistent hs.1 hs.2) (isOT_app_right (isOT_arg ho))
  have hb := protect s.atomic hw hi hm (by simpa [Groups.Protected] using hp)
  have hh := prefix_terms hb List.take_left hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  have hy : isOT (app (sumN (terms P)) x) = true := by
    change isOT (app (Snoc.arg P) x) = true
    rw [he]; exact isOT_arg ho
  unfold Snoc.arg
  rw [split_children,List.map_append,hsuf,hh,fold hy,← he]; rfl

theorem denotation (s : Graft.Seed P b) (he : Snoc.arg P = b) (hr : Represents P b N y)
    (hs : standard N) (ho : isOT y = true) : Roots N y ∧ Snoc.arg N = (match y with
      | psi _ a _ => a | z => z) := by
  obtain ⟨M,x,hw,rfl,rfl⟩ := hr
  have hv := raw s he hw hs ho
  have ha := hw.atomic s.atomic
  refine ⟨?_,hv⟩
  have ht := Snoc.root_formula ha hs.1 hs.2 (by rw [hv]; exact isOT_arg ho)
  have hb := s.normal
  rw [he] at hb
  rw [hv,spArg_app,hb,← sp_eq_spArg,sp_fold _ _ ho] at ht
  rw [← ht]
  exact atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [ht]; exact ho)

#print axioms denotation
end Ytosk.Inverse.Woods
