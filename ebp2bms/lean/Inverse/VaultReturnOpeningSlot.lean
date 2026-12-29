import Inverse.VaultReturnStableJump

/-! # Identification of the first new term on each side of a match -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem hidden_row (hs : standard M) (hv : Prior M)
    (hc : c ∈ children M i) (old : c < u) (path : Anc0 M c (u-1))
    (hidden : c ∉ CL (M.take u) i) :
    CL (M.take u) i = CL (M.take c) i := by
  have child : c ∈ children (M.take u) i := by
    rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true old⟩
  obtain ⟨A,eq,lo⟩ := cl_tail (Sibling.take hs) (prior_part hv u) child
  rw [List.take_take,min_eq_left old.le] at eq
  have nil : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have mem : k ∈ CL (M.take u) i := by rw [eq];exact List.mem_append_right _ hk
    have hm := cl_mem_children mem
    rw [children_take,List.mem_filter] at hm
    have : k < u := of_decide_eq_true hm.2
    exact not_anc_sib hc hm.1 (fun h => hidden (h ▸ mem)) (anc_between path _ (lo _ hk) (by omega))
  rwa [nil,List.append_nil] at eq

theorem first_new {A : List Nat} (hs : standard M) (hv : Prior M)
    (hc : c ∈ children M i) (old : c < u) (le : u ≤ b) (hl : b ≤ M.length)
    (eq : CL (M.take b) i = CL (M.take u) i ++ k::A) : c ≤ k := by
  have ord := cl_sorted (M.take b) i
  rw [eq] at ord
  apply le_of_not_gt
  intro lt
  have child : c ∈ children (M.take b) i := by
    rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩
  have early := cl_earlier child (show k ∈ CL (M.take b) i by simp [eq]) lt
  rw [List.take_take,min_eq_left (by omega)] at early
  obtain ⟨R,he⟩ := short_cl hs hv old.le (le.trans hl) i
  have h : k ∈ CL (M.take u) i := by rw [he];exact List.mem_append_left _ early
  exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ h _ List.mem_cons_self)

theorem Opened.slot (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hu : u < b) (hl : b < M.length) {z' : T} {R : List T}
    (eq : kids (M.take b) i = kids (M.take u) i ++ z'::R) :
    z' = (valuation (M.take b)).o c := by
  obtain ⟨S,he⟩ := short_cl hs hv hu.le hl.le i
  obtain ⟨T',ht⟩ := short_cl hs hv hu hl.le i
  have mem : c ∈ CL (M.take b) i := by rw [ht];exact List.mem_append_left _ f.counted
  rw [he,List.mem_append] at mem
  have h := mem.resolve_left f.hidden
  cases S with
  | nil => contradiction
  | cons k S =>
    have le := first_new hs hv f.child f.old hu.le hl.le he
    have ord := cl_sorted (M.take b) i
    rw [he] at ord
    obtain rfl : c = k := (List.mem_cons.mp h).resolve_right
      (fun m => le.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ m))
    rw [Divergence.kids,he,List.map_append,List.map_cons,Divergence.kids] at eq
    exact (prefix_slot eq.symm (by simp)).2


theorem Replay.hidden (hs : standard M) (hv : Prior M) (v : Replay M x y a r u)
    (f : Opened M x (x+m) (x+u)) :
    a+m ∈ children M a ∧ a+m ∉ CL (M.take (a+u)) a := by
  have := v.before
  have := v.size
  have := (mem_children f.child).1
  have := f.old
  have X := (sInvXJ_std hs.1 hs.2).1
  have ha : Anc0 M a (a+m) :=
    (v.same.ancestor (by omega : m ≤ u) (Nat.zero_le _) (v.same.depth (by omega))).mp (anc0_of_child f.child)
  obtain ⟨k,hk,hp⟩ := child_toward ha (by omega) (by omega)
  obtain rfl : k = a+m := by
    by_contra hn
    have := anc0_e0_lt hp hn
    have := X.r0p _ _ (mem_children_iff.mp hk).2
    have := X.r0p _ _ (mem_children_iff.mp f.child).2
    have := v.depth
    have := v.same.depth (by omega : m < u)
    omega
  have leaf := (f.leaf hs (by omega)).1
  have path := anc_between (anc0_of_child leaf) (x+u-1) (by omega) (by omega)
  have eq := hidden_row hs hv f.child f.old path f.hidden
  have len := congrArg List.length (v.rows u v.pos le_rfl)
  have prev := congrArg List.length (v.rows m (by omega) (by omega))
  obtain ⟨R,he⟩ := short_cl hs hv (by omega : a+m ≤ a+u) v.size a
  simp only [Divergence.kids,List.length_map,he,List.length_append,eq] at len prev
  have nil := List.length_eq_zero_iff.mp (by omega : R.length = 0)
  rw [nil,List.append_nil] at he
  refine ⟨hk,?_⟩
  rw [he]
  intro h
  have := (mem_children (cl_mem_children h)).2
  rw [List.length_take] at this
  omega


#print axioms Opened.slot
#print axioms Replay.hidden
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
