import Inverse.VaultReturnSharedRoot

/-! # A later high summand bounds every intervening upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}

variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

structure LateHigh (M : Mat) (x b a k : Nat) : Prop where
  mem : k ∈ CL (M.take b) x
  mid : entry M 1 x < entry M 1 k
  bot : entry M 2 k = 1
  high : (valuation M).v a < (valuation (M.take b)).v k

theorem ExitPoint.later_high (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (f : ExitPoint M i c u)
    (l : u+1 < b) (hl : b < M.length) (child : u+1 ∈ children M i)
    (jump : upg M u = some (u+1)) (high : entry M 1 i < entry M 1 k) (top : entry M 2 k = 1)
    (hk : k ∈ CL (M.take b) i) (ck : c < k) :
    (valuation (M.take b)).v k ≤ (valuation (M.take b)).v u := by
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
    rw [stable]
    apply (prior_v_le H.std hv kb (by omega : b ≤ p) (by omega)).trans
    exact twins_le X ht (by rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩)
      (by rw [children_take,List.mem_filter];exact ⟨mem.1,decide_eq_true (by omega)⟩) lt'
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),top])
  rw [e]

theorem LateHigh.jump (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (late : LateHigh M x b a k)
    (bl : b < M.length) (hz : entry M 2 x = 0)
    (pt : ExitPoint M x c j) (ck : c < k) (next : j+1 ∈ children M x) :
    j+1 ≤ k ∧ upg M j = some (j+1) ∧ (valuation M).v a < (valuation (M.take b)).v (j+1) := by
  have mem := cl_mem_children late.mem
  rw [children_take,List.mem_filter] at mem
  have kb : k < b := of_decide_eq_true mem.2
  have jk : j+1 ≤ k := by
    by_contra! bad
    exact not_anc_sib pt.child mem.1 ck.ne (anc_between pt.path _ ck.le (by omega))
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have col' := t_child_col X (mem_children_iff.mp mem.1).2 (mem_children mem.1).2 late.bot late.mid next jk
  have := X.r1s _ _ (mem_children_iff.mp mem.1).2
  have := late.mid
  have jump := pt.forward H.std hz next ((e1_of_col col').trans (show entry M 1 k = entry M 1 x+1 by omega)) ((e2_of_col col').trans late.bot)
  refine ⟨jk,jump,late.high.trans_le ?_⟩
  rw [← left_jump H.std hv bl (by omega : j+1 < b) jump]
  exact pt.later_high H hv ht (by omega) bl next jump late.mid late.bot late.mem ck
theorem InnerSlot.split (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (start : StrictWindow M x b y t) (le : u ≤ t)
    (rise : (valuation M).v y < (valuation M).v a)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w)
    (v : InnerEnd M y i a r u P)
    (slot : InnerSlot M x b y i k a u m E) :
    (valuation M).o (i+m) < (valuation (M.take b)).o (x+m) ∨
    ∃ e, x+m < e ∧ LateHigh M x b a e := by
  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨C,eb⟩ := slot.source
  have := last.heart.before
  have := v.size
  have := start.len
  have := start.before
  have bl := start.size
  have := v.long
  have sizes := congrArg List.length (v.prior u (by omega) le_rfl)
  have keys := (start.rows u v.long le).keys x le_rfl (by omega)
  rw [show x+(y-x)=y by omega,ea] at keys
  have len := v.bound
  simp only [Divergence.kids,keys,eb,List.length_map,List.length_append,List.length_singleton] at sizes len
  obtain ⟨R,er⟩ := short_cl hs hv (by omega : x+u ≤ b) bl.le x
  rw [ea,List.append_assoc,List.singleton_append] at er
  obtain ⟨S,eq⟩ := (last.path.move last.toVisit).sublist
  have es := front
  rw [eq,List.append_assoc] at es
  rw [Divergence.kids,er,List.map_append,List.map_cons,List.append_assoc,List.singleton_append] at es
  rcases (show A.length ≤ P.length by omega).lt_or_eq with lt|eq
  · right
    have late := congrArg (List.drop (A.length+1)) es
    rw [List.drop_append,List.length_map,List.drop_eq_nil_of_le (by simp),
      List.nil_append,Nat.add_sub_cancel_left,List.drop_succ_cons,List.drop_zero,
      List.drop_append_of_le_length (by omega)] at late
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (show w ∈ R.map (valuation (M.take b)).o by rw [late];simp)
    have col : e ∈ CL (M.take b) x := by simp [er,he]
    have tall' := (last.toVisit.tall _ (List.mem_append_right P (List.mem_singleton_self _))).2
    obtain ⟨c,hc⟩ := start.mem
    obtain ⟨mid,bot,_⟩ := high_in_prefix hs hv safe bl hc start.zero col (by
      rw [start.same]
      exact (succ_le_of_lt rise).trans_lt tall'.above)
    refine ⟨e,(sib_order (cl_sorted _ _) er).2 _ he,col,mid,bot,?_⟩
    have tall := (last.toVisit.tall _ (List.mem_append_right P (List.mem_singleton_self _))).2.above
    have st := Sibling.take (i:=b) hs
    rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (mem_children (cl_mem_children col)).2,lev_psi] at tall
    exact tall
  left
  obtain ⟨D',ed,_⟩ := extend hs hv (by omega : i+u ≤ M.length) eb
  obtain ⟨e,T',drop,lower,_⟩ := last.drop
  rw [Divergence.kids,ed,List.map_append,List.map_cons] at drop
  exact ((prefix_slot drop (by simp;omega)).2.trans_lt lower).trans_eq (prefix_slot es (by simp;omega)).2.symm

#print axioms LateHigh.jump
#print axioms InnerSlot.split
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
