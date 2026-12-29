import Inverse.VaultReturnInnerFloor

/-! # Control a lowered column at any depth via its middle parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure ExitPoint (M : Mat) (i c u : Nat) : Prop where
  child : c ∈ children M i
  path : Anc0 M c u
  par : Ytosk.par M 1 u = some i
  bot : entry M 2 u = 0

theorem ExitPoint.exit (hs : standard M) (hv : Prior M)
    (f : ExitPoint M i c u) (hz : entry M 2 i = 0)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c) :
    u+1 ∈ children M i ∧ upg M u = some (u+1) := by
  have := (mem_children f.child).1
  have := f.path.le
  obtain ⟨mid,top⟩ := branch.high _ f.child (by omega)
  have bot := f.bot
  have ne : c ≠ u := by rintro rfl;omega
  have par := f.par
  have X := (sInvXJ_std hs.1 hs.2).1
  have eq := T0H10Core.par1_row_eq_succ X.r1s par
  by_cases deep : entry M 0 i + 1 < entry M 0 (u+1)
  · have jump := upg_of_anc_target (by omega) (by omega) bot par
      (par1_of_child (mem_children_iff.mp f.child).2 (by omega))
      (by rw [entry_col M c,X.r0p _ _ (mem_children_iff.mp f.child).2,top,hz,mid];simp [eq]) f.path ne deep
    exact (lt.ne (left_jump hs hv hl l jump)).elim
  obtain ⟨j,hj,a⟩ := child_toward (anc_between branch.path (u+1) (by omega) (by omega))
    (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  obtain rfl : j = u+1 := by by_contra n;have := anc0_e0_lt a n;omega
  obtain ⟨hi,top'⟩ := branch.high _ hj (by omega)
  refine ⟨hj,?_⟩
  unfold upg
  rw [if_neg (by omega),par]
  exact if_pos ⟨par1_of_child (mem_children_iff.mp hj).2 (by omega),by
    rw [entry_col M (u+1),X.r0p _ _ (mem_children_iff.mp hj).2,hi,top',hz];simp [eq]⟩

theorem ExitPoint.later (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : ExitPoint M i c u) (hz : entry M 2 i = 0)
    (branch : HighBranch M i (b-1)) (l : u+1 < b) (hl : b < M.length)
    (lt : (valuation (M.take b)).v u < (valuation (M.take b)).v c)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
  obtain ⟨child,jump⟩ := f.exit H.std hv hz branch l hl lt
  have := H.len
  have := f.path.le
  have := (mem_children f.child).1
  have mem := cl_mem_children hk
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have uk : u+1 ≤ k := by
    by_contra! bad
    have ha := f.path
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
theorem ExitPoint.target (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : ExitPoint M i c u) (hz : entry M 2 i = 0)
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
    exact tall.not_ge ((f.later H hv ht hz branch l hl (le.trans_lt lt) col ck).trans le)
  exact ⟨same,(prefix_slot total (by simp [same])).2.symm⟩




variable {B L : List T}
theorem Visit.exit_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q B P w)
    (f : ExitPoint M i c u) (mid : entry M 1 c = entry M 1 i+1) (bot : entry M 2 c = 1)
    (hl : u < M.length) (ru : rk false u < rk true i) (earlier : c < k)
    (above : (valuation M).v a < (valuation M).v c) :
    (valuation M).v a ≤ (valuation M).v u := by
  obtain ⟨ci,path,hp,zero⟩ := f
  have hk := cl_mem_children step.child
  have hi := (mem_children ci).1.trans (mem_children ci).2
  have gt := strict_guard h (le1_par1_up (le1_self hi) hp hl)
    (par_lt _ _ _ _ hp).ne' (ru.trans hr)
  have := par1_entry_lt hp
  have lt : u < k := by
    by_contra! hle
    exact not_anc_sib ci hk earlier.ne (anc_between path k earlier.le hle)
  have rk' := (h.rank _ (mem_children hk).2).1.trans (rank_at_child h step.child)
  rcases step.next with ⟨_,_,eq⟩|⟨_,heart⟩
  · exact eq.trans_le gt.le
  rcases step.place with rfl|⟨ha,lev,top⟩
  · have := heart.mid
    rw [raised_one H h hk ((h.rank _ hi).1.trans hr) heart.bottom (by omega),
      add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans hr))]
    exact succ_le_of_lt gt
  have high : entry M 1 i < entry M 1 k := by have := heart.mid;omega
  rcases exit_next H.std ci mid bot heart.zero path hp zero hk earlier high top with
    jump|⟨child,_,jump⟩
  · rw [upgraded h hl (ru.trans hr) (by omega) zero jump]
    exact above.le
  have rj := (((h.rank _ hl).2.2 (by omega)).2.1 zero _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) zero jump,step.value]
  rcases lt_or_eq_of_le (show u+1 ≤ k from lt) with l|eq
  · have ready : Ready M (valuation M) rk i :=
      ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
    exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
      (fun _ hx sm => hh _ hx (sm.trans hr)) child hk l high top rj rk'
  rw [eq]








#print axioms ExitPoint.target
#print axioms Visit.exit_floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
