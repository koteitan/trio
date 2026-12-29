import Inverse.VaultReturnOldLevel

/-! # The first non-bump under a high child, including an already counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem nonbump_zero (hs : standard M) (bot : entry M 2 c = 1)
    (child : j ∈ children M c) (ne : col M j ≠ bump M c) : entry M 2 j = 0 := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have le := X.loc.2.1 _ _ bot child
  by_contra h
  have hp := (mem_children_iff.mp child).2
  have mid := le.antisymm (J _ _ h hp)
  have := X.z2 j
  apply ne
  rw [col_eq_entries,Ytosk.bump,X.r0p _ _ hp,mid,show entry M 2 j = 1 by omega]

theorem empty_top (hs : standard M) (bot : entry M 2 c = 1) (nil : CL M c = []) :
    topped M c = true := by
  unfold topped
  cases e : (children M c).getLast? with
  | none => rfl
  | some j =>
    apply decide_eq_true
    by_contra ne
    have child := List.mem_of_getLast? e
    have h : j ∈ CL M c :=
      List.mem_filter.mpr ⟨child,decide_eq_true (counted_zero (nonbump_zero hs bot child ne))⟩
    simp [nil] at h

structure FirstZero (M : Mat) (i c u : Nat) : Prop where
  child : c ∈ children M i
  old : c < u
  high : entry M 1 c = entry M 1 i + 1
  bot : entry M 2 c = 1
  top : topped (M.take u) c = true
  leaf : u ∈ children M c ∧ entry M 2 u = 0 ∧ entry M 1 u ≤ entry M 1 c

theorem FirstZero.first (hs : standard M) (f : FirstZero M i c u) :
    ∃ L, CL M c = u::L := by
  obtain ⟨leaf,bot,_⟩ := f.leaf
  have mem : u ∈ CL M c := List.mem_filter.mpr ⟨leaf,decide_eq_true (counted_zero bot)⟩
  obtain ⟨A,B,eq⟩ := List.append_of_mem mem
  have nil : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm : k ∈ CL M c := by rw [eq];exact List.mem_append_left _ hk
    have lt := (sib_order (cl_sorted _ _) eq).1 _ hk
    have ch : k ∈ children (M.take u) c := by
      rw [children_take,List.mem_filter];exact ⟨cl_mem_children hm,decide_eq_true lt⟩
    have e := bump_of_topped (Sibling.take hs) ch f.top
    rw [col_take _ lt,bump_take _ f.old] at e
    exact (show Counted M c k from of_decide_eq_true (List.mem_filter.mp hm).2).1 e
  exact ⟨B,by rwa [nil,List.nil_append] at eq⟩



theorem FirstZero.exit (hs : standard M) (hv : Prior M) (f : FirstZero M i c u)
    (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    u+1 ∈ children M i ∧ upg M u = some (u+1) := by
  have := f.high
  have := f.old
  have := (mem_children f.child).1
  obtain ⟨leaf,zero,_⟩ := f.leaf
  have path := anc_between branch.path (u+1) (by omega) (by omega)
  rcases same_row_next hs hz f.child f.high f.bot leaf (by omega) zero (by omega) path with
    h|⟨hc,go⟩
  · exact (lt.ne (left_jump hs hv hl l h)).elim
  obtain ⟨high,bot⟩ := branch.high _ hc (by omega)
  exact ⟨hc,go high bot⟩

theorem FirstZero.only (hs : standard M) (hv : Prior M) (f : FirstZero M i c u)
    (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    (valuation (M.take b)).o c =
      psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  obtain ⟨child,jump⟩ := f.exit hs hv hz mid branch l hl lt
  have X := (sInvXJ_std hs.1 hs.2).1
  have st := Sibling.take (i:=b) hs
  have hg := (hv _ hl).1.1
  have cons := consistent st.1 st.2
  have := f.old
  have hu : u < (M.take b).length := by rw [List.length_take];omega
  have em : CL (M.take b) u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm := cl_mem_children hk
    rw [children_take,List.mem_filter] at hm
    exact (mem_children hm.1).1.ne' (leaf_of_upg_next X.r0p jump _ (anc0_of_child hm.1))
  obtain ⟨leaf,zero,_⟩ := f.leaf
  have row : CL (M.take b) c = [u] := by
    have mem := zero_take leaf zero (by omega : u < b)
    obtain ⟨L,R,eq⟩ := List.append_of_mem mem
    have ord := sib_order (cl_sorted _ _) eq
    have both (k) (hk : k ∈ CL (M.take b) c) : k = u := by
      have ch := cl_mem_children hk
      rw [children_take,List.mem_filter] at ch
      have := sib_before_lt (mem_children_iff.mp child).2 f.child (by omega) ch.1
      by_contra ne
      have late := f.old
      have h : k ∈ children (M.take u) c := by
        rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩
      have e := bump_of_topped (Sibling.take hs) h f.top
      rw [col_take M (by omega),bump_take M late] at e
      exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hk).2).1
        (by rwa [col_take M (by omega),bump_take M (by omega)])
    have lnil : L = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.1 k hk).ne (both k (by rw [eq];simp [hk])))
    have rnil : R = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun k hk => (ord.2 k hk).ne' (both k (by rw [eq];simp [hk])))
    rwa [lnil,rnil,List.nil_append] at eq
  rw [o_cl_eq cons hg (by rw [List.length_take];omega : c < (M.take b).length),
    row,List.map_singleton,o_cl_eq cons hg hu,em]
  change psi _ (spArg _ z (sumN [Om ((valuation (M.take b)).v u)])) z = _
  unfold Om
  rw [sumN_single (isOT_psi_zz (hg.ot_v _ hu))]
  simp [spArg,step,show Ytosk.lt z z = false from rfl]



theorem FirstZero.later (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : FirstZero M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
  obtain ⟨child,jump⟩ := f.exit H.std hv hz mid branch l hl lt
  have := H.len
  have := f.old
  have := (mem_children f.child).1
  have mem := cl_mem_children hk
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have uk : u+1 ≤ k := by
    by_contra! bad
    have ha := anc0_of_child (f.leaf).1
    exact not_anc_sib f.child mem.1 ck.ne (anc_between ha _ ck.le (by omega))
  rw [left_jump H.std hv hl l jump]
  rcases uk.lt_or_eq with lt'|e
  · have stable : (valuation (M.take b)).v (u+1) = (valuation (M.take p)).v (u+1) := by
      apply stable_jump H.std hv child (by simpa) l (by omega) (by omega)
      intro e he le
      obtain ⟨A,B,eq⟩ := List.append_of_mem hk
      have ord := cl_sorted (M.take b) i
      rw [eq] at he ord
      have ea := (List.mem_append.mp he).resolve_right (fun hm => by
        rcases List.mem_cons.mp hm with rfl|hm
        · omega
        have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hm
        omega)
      have loc : CL ((M.take p).take b) i = A ++ k::B := by
        rw [List.take_take,min_eq_left (by omega)];exact eq
      obtain ⟨_,_,same,_⟩ := extend (Sibling.take H.std) (prior_part hv p)
        (by rw [List.length_take];omega) loc
      rw [List.take_take,min_eq_left (by omega)] at same
      obtain ⟨D,E,rfl⟩ := List.append_of_mem ea
      rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at same
      exact (prefix_slot same (by simp)).2.le
    have st := Sibling.take (i:=p) H.std
    have X := (sInvXJ_std st.1 st.2).1
    obtain ⟨high,top⟩ := branch.high _ mem.1 (by omega)
    rw [stable]
    apply (prior_v_le H.std hv kb (by omega : b ≤ p) (by omega)).trans
    exact twins_le X ht (by rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩)
      (by rw [children_take,List.mem_filter];exact ⟨mem.1,decide_eq_true (by omega)⟩) lt'
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top])
  rw [e]




#print axioms FirstZero.only
#print axioms FirstZero.later
#print axioms FirstZero.first
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
