import Inverse.VaultReturnStableTail

/-! # A high leaf may follow earlier counted children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure HighLeaf (M : Mat) (i c u : Nat) : Prop where
  child : c ∈ children M i
  old : c < u
  high : entry M 1 c = entry M 1 i + 1
  bot : entry M 2 c = 1
  leaf : u ∈ children M c ∧ entry M 2 u = 0 ∧ entry M 1 u ≤ entry M 1 c

theorem HighLeaf.exit (hs : standard M) (hv : Prior M) (f : HighLeaf M i c u)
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

theorem HighLeaf.later (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : HighLeaf M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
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

variable {U w : T} {P D : List T} {A : List Nat}
theorem HighLeaf.target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : HighLeaf M i c u) (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (le : (valuation (M.take b)).v u ≤ U) (lt : U < (valuation (M.take b)).v c)
    (total : kids (M.take b) i = (P ++ [w]) ++ D) (tall : U < lev w)
    (eq : CL (M.take u) i = A ++ [c]) (len : A.length ≤ P.length) :
    A.length = P.length ∧ w = (valuation (M.take b)).o c := by
  obtain ⟨R,er⟩ := short_cl H.std hv (by omega : u ≤ b) hl.le i
  rw [eq,List.append_assoc,List.singleton_append] at er
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at total
  have same : A.length = P.length := by
    by_contra h
    have late := congrArg (List.drop (A.length+1)) total
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    have mem : w ∈ R.map (valuation (M.take b)).o := by rw [late];simp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    have ck := (sib_order (cl_sorted _ _) er).2 k hk
    have col : k ∈ CL (M.take b) i := by simp [er,hk]
    have st := Sibling.take (i:=b) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall.not_ge ((f.later H hv ht hz mid branch l hl (le.trans_lt lt) col ck).trans le)
  exact ⟨same,(prefix_slot total (by simp [same])).2.symm⟩


theorem HighLeaf.closed (hs : standard M) (hv : Prior M) (f : HighLeaf M i c u)
    (hz : entry M 2 i = 0) (mid : entry M 1 u = entry M 1 i+1)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    CL (M.take b) c = CL (M.take u) c ++ [u] ∧
    (valuation (M.take b)).o u = Om ((valuation (M.take b)).v u) := by
  obtain ⟨child,jump⟩ := f.exit hs hv hz mid branch l hl lt
  have := f.old
  have X := (sInvXJ_std hs.1 hs.2).1
  have st := Sibling.take (i:=b) hs
  have hu : u < (M.take b).length := by rw [List.length_take];omega
  have em : CL (M.take b) u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm := cl_mem_children hk
    rw [children_take,List.mem_filter] at hm
    exact (mem_children hm.1).1.ne' (leaf_of_upg_next X.r0p jump _ (anc0_of_child hm.1))
  refine ⟨?_,by rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 hu,em];rfl⟩
  obtain ⟨leaf,zero,_⟩ := f.leaf
  have eq := cl_snoc hs hv leaf (zero_take leaf zero (Nat.lt_succ_self _))
  obtain ⟨R,er⟩ := short_cl hs hv l.le hl.le c
  rw [eq] at er
  have nil : R = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have mem : k ∈ CL (M.take b) c := by simp [er,hk]
    have ch := cl_mem_children mem
    rw [children_take,List.mem_filter] at ch
    have := sib_before_lt (mem_children_iff.mp child).2 f.child (by omega) ch.1
    have ord := cl_sorted (M.take b) c
    rw [er] at ord
    have := (List.pairwise_append.mp ord).2.2 u (by simp) k hk
    omega
  rwa [nil,List.append_nil] at er


#print axioms HighLeaf.target
#print axioms HighLeaf.closed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
