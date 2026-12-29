import Inverse.VaultReturnInnerDrop

/-! # Only the next column must remain below the parent of a revealed term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem Opened.sole (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (child : u+1 ∈ children M i) (hl : b < M.length) (l : u+1 < b) :
    (valuation (M.take b)).o c =
      psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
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
    have := (mem_children hm.1).1
    have inside := (anc0_of_child (f.leaf hs (by omega)).1).trans (anc0_of_child hm.1)
    exact not_anc_sib f.child child (by omega) (anc_between inside _ (by omega) (by omega))
  obtain ⟨leaf,zero,_⟩ := f.leaf hs (by omega)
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
      have e := bump_of_topped (Sibling.take hs) h (f.change hs (by omega)).1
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


theorem Opened.later_high (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : Opened M i c u)
    (l : u+1 < b) (hl : b < M.length) (child : u+1 ∈ children M i)
    (jump : upg M u = some (u+1)) (high : entry M 1 i < entry M 1 k) (top : entry M 2 k = 1)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
  have := H.len
  have := f.old
  have := (mem_children f.child).1
  have mem := cl_mem_children hk
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have uk : u+1 ≤ k := by
    by_contra! bad
    have ha := anc0_of_child (f.leaf H.std (by omega)).1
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
    have := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp mem.1).2
    rw [stable]
    apply (prior_v_le H.std hv kb (by omega : b ≤ p) (by omega)).trans
    exact twins_le X ht (by rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩)
      (by rw [children_take,List.mem_filter];exact ⟨mem.1,decide_eq_true (by omega)⟩) lt'
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top])
  rw [e]


variable {U w z' : T} {P R D : List T}

theorem Opened.inner_target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : Opened M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (active : Anc0 M i (u+1)) (safe : PriorSafe M) (rootMem : ∃ j, i ∈ CL (M.take b) j) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (tall : succ ((valuation (M.take b)).v i) < lev w) (bound : U < lev w)
    (eq : P ++ [w] = kids (M.take u) i ++ z'::R) :
    P = kids (M.take u) i ∧ w = psi ((valuation (M.take b)).v c) (Om ((valuation (M.take b)).v u)) z := by
  have small := le.trans_lt lt
  have len : u < b := by omega
  have full := total
  rw [eq,List.append_assoc,List.cons_append] at full
  have slot := f.slot H.std hv len hl full
  obtain ⟨leaf,bot,_⟩ := f.leaf H.std (by omega)
  have := f.high
  obtain jump|⟨child,go⟩ := same_row_next H.std hz f.child f.high f.bot leaf (by omega) bot (by omega) active
  · exact (small.ne (left_jump H.std hv hl l jump)).elim
  rw [f.sole H.std hv child hl l] at slot
  obtain ⟨A,ea⟩ := f.cut H.std hv len hl.le
  have tail : (List.map (valuation (M.take b)).o A) = R ++ D := by
    rw [Divergence.kids,ea,List.map_append,List.map_cons,Divergence.kids] at full
    have e := (prefix_slot full (by simp)).1
    rw [e] at full
    exact (List.cons.inj (List.append_cancel_left full)).2
  rcases nil_or_snoc R with rfl|⟨S,v,rfl⟩
  · have last : w = z' := by simpa using congrArg List.getLast? eq
    rw [last] at eq
    exact ⟨List.append_cancel_right eq,last.trans slot⟩
  rw [← List.cons_append,← List.append_assoc] at eq
  have last : w = v := Option.some.inj ((List.getLast?_eq_some_iff.mpr ⟨P,rfl⟩).symm.trans
    (List.getLast?_eq_some_iff.mpr ⟨_,eq⟩))
  subst v
  have mem : w ∈ A.map (valuation (M.take b)).o := by simp [tail]
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  have ord := cl_sorted (M.take b) i
  rw [ea] at ord
  have ck := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 k hk
  have col : k ∈ CL (M.take b) i := by simp [ea,hk]
  obtain ⟨j,hj⟩ := rootMem
  obtain ⟨high,top,_⟩ := high_in_prefix H.std hv safe hl hj hz col tall
  have ch := cl_mem_children col
  rw [children_take,List.mem_filter] at ch
  have uk : u+1 ≤ k := by
    by_contra! bad
    exact not_anc_sib f.child ch.1 ck.ne (anc_between (anc0_of_child leaf) _ ck.le (by omega))
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have colEq := t_child_col X (mem_children_iff.mp ch.1).2 (mem_children ch.1).2 top high child uk
  have := X.r1s _ _ (mem_children_iff.mp ch.1).2
  have jump := go ((e1_of_col colEq).trans (show entry M 1 k = entry M 1 i+1 by omega)) ((e2_of_col colEq).trans top)
  have st := Sibling.take (i:=b) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at bound
  exact (bound.not_ge ((f.later_high H hv ht l hl child jump high top col ck).trans le)).elim




#print axioms Opened.inner_target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
