import Inverse.VaultReturnInnerBound

/-! # Cut the inner replay at the earlier of the two differences -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem HighBranch.at_match (hs : standard M) (f : HighBranch M x b)
    (v : HeartMatch M x i r t) (pos : 0 < t) (end' : x+t-1 ≤ b)
    (xl : x+t ≤ M.length) (depth : entry M 0 x ≤ entry M 0 i) :
    HighBranch M i (i+t-1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  constructor
  · have e := v.ancestor (by omega : t-1 ≤ t) (Nat.zero_le _) (v.depth (by omega))
    simp only [Nat.add_zero] at e
    rw [show i+t-1 = i+(t-1) by omega]
    exact e.mp (anc_between f.path _ (by omega) (by omega))
  intro k hk hl
  have := (mem_children hk).1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le this.le
  have hu : u < t := by omega
  have path := anc_between f.path (x+u) (by omega) (by omega)
  obtain ⟨m,hm,anc⟩ := child_toward path (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hm).2
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  have := v.depth hu
  obtain rfl : m = x+u := by
    by_contra h
    have := anc0_e0_lt anc h
    omega
  obtain ⟨high,top⟩ := f.high _ hm (by omega)
  have guard := le1_par1_up (le1_self (by omega : x < M.length))
    (par1_of_child (mem_children_iff.mp hm).2 (by omega)) (by omega : x+u < M.length)
  have first := v.middle pos
  have mid := v.middle hu
  have bot := e2_of_col (v u hu)
  change entry M 2 (i+u) = entry M 2 (x+u) at bot
  simp only [Nat.add_zero,if_pos guard,if_pos (le1_self (by omega : x < M.length))] at first mid
  omega



structure InnerEnd (M : Mat) (y i a r t : Nat) (P : List T) : Prop where
  long : 1 < t
  before : y < a
  size : a+t ≤ M.length
  start : HeartMatch M y i r t
  finish : HeartMatch M y a (r+1) t
  link : HeartMatch M i a 1 t
  ge : (valuation M).v y ≤ (valuation M).v a
  prior : ∀ u, 0 < u → u ≤ t → kids (M.take (i+u)) i =
    (kids (M.take (y+u)) y).map (sh ((valuation M).v y) ((valuation M).v i))
  rows : ∀ u, 0 < u → u ≤ t → kids (M.take (a+u)) a =
    (kids (M.take (y+u)) y).map (sh ((valuation M).v y) ((valuation M).v a))
  bound : (kids (M.take (y+t)) y).length ≤ P.length+1
  fixed : P.map (sh ((valuation M).v y) ((valuation M).v a)) = P
  source : HighBranch M i (i+t-1)
  target : HighBranch M a (a+t-1)

theorem InnerStart.cut (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : InnerStart M x b y t)
    (prev : Before M p rk (rk true y)) (sm : rk true y < rk true n)
    (front : kids (M.take b) x = B ++ R)
    (pivotHigh : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w)
    (rep : InnerReplay M y i a r s) (long : 1 < s) :
    InnerEnd M y i a r (min t s) P := by
  have := start.long
  have := start.rightLen
  have := last.heart.before
  have := rep.final.before
  have := rep.final.size
  have ge := (last.path.absorbs H h hh prev sm start.bot).2.1
  have dep : entry M 0 y ≤ entry M 0 i := by
    have hit := rep.start.depth (by omega : 0 < s)
    simp only [Nat.add_zero] at hit
    omega
  refine ⟨by omega,rep.final.before,by omega,fun _ lt => rep.start _ (by omega),
    fun _ lt => rep.final.same _ (by omega),fun _ lt => rep.link _ (by omega),rep.final.ge,
    fun _ hu le => rep.prior _ hu (by omega),fun _ hu le => rep.final.rows _ hu (by omega),
    start.bound H.std hv h sm ge front last rep (by omega) (by omega) (by omega),
    start.fixed H hv ht safe h hh prev sm front pivotHigh last,?_,?_⟩
  · exact start.right.at_match H.std (r:=r) (fun _ lt => rep.start _ (by omega))
      (by omega) (by omega) (by omega) dep
  exact start.right.at_match H.std (r:=r+1) (fun _ lt => rep.final.same _ (by omega))
    (by omega) (by omega) (by omega) rep.final.depth

theorem InnerEnd.pos (v : InnerEnd M y i a r t P) : 0 < t := by have := v.long;omega


theorem LastRise.inner_full (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ e, kids (M.take (y+t)) y = P ++ [e] ∧
      sh ((valuation M).v y) ((valuation M).v i) e < w ∧
      w ≤ sh ((valuation M).v y) ((valuation M).v a) e := by
  have sm := last.path.rank.trans_lt hr
  have := last.heart.before
  have := v.before
  have := v.size
  have hi := last.heart.before.trans last.size
  have ov := h.sub _ hy ((h.rank _ hy).1.trans hr)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have ow := h.sub _ last.size ((h.rank _ last.size).1.trans (last.smaller.trans sm))
  have le := shorter_row H hv h hh sm (by omega : i+t < M.length)
  obtain ⟨e,R,er,lt,_⟩ := last.drop
  rw [v.prior t v.pos le_rfl,er] at le
  have lost := miss
  have term := v.rows t v.pos le_rfl
  rw [term] at lost
  have row := short_row H.std hv v.pos (by omega : y+t < M.length)
  exact RowLe.last ov ou ow ge v.ge (fun _ he => (row.1 _ he).1)
    (fun _ he => (last.sorted.1 _ (List.mem_append_left _ he)).1) v.fixed v.bound le lt lost

theorem LastRise.inner_full_source (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ D c, CL (M.take (i+t)) i = D ++ [c] ∧ D.length = P.length ∧
      (valuation (M.take (i+t))).o c < w ∧
      w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+t))).o c) := by
  obtain ⟨e,eq,lt,le⟩ := last.inner_full H hv h hh hy hr v ge miss
  have start := v.prior t v.pos le_rfl
  rw [eq,List.map_append,List.map_singleton] at start
  obtain ⟨D,c,R,he,hd,hc⟩ := map_split start
  have len := congrArg List.length start
  rw [Divergence.kids,he] at len
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at len
  have dl := congrArg List.length hd
  simp only [List.length_map] at dl
  have empty := List.length_eq_zero_iff.mp (show R.length = 0 by omega)
  subst R
  refine ⟨D,c,he,dl,hc.trans_lt lt,?_⟩
  have hi := last.heart.before.trans last.size
  have ov := h.sub _ hy ((h.rank _ hy).1.trans hr)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans (last.path.rank.trans_lt hr))
  have := v.before
  have := v.size
  have row := short_row H.std hv v.pos (by omega : y+t < M.length)
  rw [eq] at row
  rw [hc,join_sh ov ou ge (row.1 e (by simp)).1]
  exact le



theorem LastRise.inner_full_level (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ D c, CL (M.take (i+t)) i = D ++ [c] ∧ D.length = P.length ∧ c < k ∧
      (valuation M).v a < (valuation (M.take (i+t))).v c ∧
      (valuation (M.take (i+t))).o c < w ∧
      w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+t))).o c) := by
  obtain ⟨D,c,he,dl,lt,le⟩ := last.inner_full_source H hv h hh hy hr v ge miss
  have sm := last.path.rank.trans_lt hr
  have hi := last.heart.before.trans last.size
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have ow := h.sub _ last.size sa
  have := last.heart.before
  have := v.long
  have := v.size
  have cut : i+t < M.length := by omega
  have st := Sibling.take (i:=i+t) H.std
  have good := (hv _ cut).1.1
  have hc : c ∈ CL (M.take (i+t)) i := by simp [he]
  have hl := (mem_children (cl_mem_children hc)).2
  have big := shift_level ou ow (strict_guard h last.heart.guard last.heart.before.ne' sa)
    (good.ot_o _ hl) (last.double H hv h hr (by omega)) le
  rw [o_cl_eq (consistent st.1 st.2) good hl,lev_psi] at big
  obtain ⟨R,full,_⟩ := extend H.std hv cut.le he
  have ck := last.toVisit.after h hh sm full dl.le
  refine ⟨D,c,he,dl,lt_of_le_of_ne ck ?_,big,lt,le⟩
  intro eq
  subst c
  rw [last.value] at big
  rw [List.length_take] at hl
  have := H.len
  have sk := (h.rank _ (mem_children (cl_mem_children last.child)).2).1.trans
    ((rank_at_child h last.child).trans sm)
  exact big.not_ge ((prior_v_le H.std hv (by omega) (by omega : i+t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : k < p)).2 sk))



theorem LastRise.inner_at_cut (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n) (prev : Before M p rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i)
    (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) : BeforeCut M i k a t P w := by
  obtain ⟨D,c,he,dl,ck,lo,low,big⟩ := last.inner_full_level H hv h hh hy hr v ge miss
  have := v.long
  have := v.size
  have := last.heart.before
  have cut : i+t < M.length := by omega
  have st := Sibling.take (i:=i+t) H.std
  have good := (hv _ cut).1.1
  have len : i+t-1+1 = (M.take (i+t)).length := by rw [List.length_take];omega
  have sm := last.path.rank.trans_lt hr
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have abs : Absorbs ((valuation M).v i) ((valuation M).v a) := by
    have le := last.ge
    rw [last.value] at le ⊢
    rcases child_increment H h hh (fun nn h' => prev nn (h'.trans_le last.path.rank))
        sm last.heart.zero last.child le with eq|⟨S,eq⟩
    · rw [eq];exact fun _ _ _ => rfl
    rw [eq];exact fun _ _ h' => add_omega_absorb h'
  have hc : c ∈ CL (M.take (i+t)) i := by simp [he]
  have child := cl_mem_children hc
  have child' := child
  rw [children_take,List.mem_filter] at child'
  have ci := (mem_children child).1
  have cl : c < i+t := of_decide_eq_true child'.2
  obtain ⟨mid,top⟩ := v.source.high _ child'.1 (by omega)
  have root := read_prefix H.std hv cl ci cut.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp child'.1).2 (by omega)))
  have path := anc0_to_take v.source.path (by omega : i+t-1 < i+t)
  have shape := shift_case st good path len
    (by rw [entry_take M 2 (by omega),last.heart.zero]) he dl
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) (h.sub _ last.size sa)
    (by rwa [root]) (by rwa [root]) lo low (by rwa [root])
  refine ⟨miss,?_,D,c,he,dl,ck,lo,low,big,shape⟩
  rcases shape with ⟨_,_,u,j,hu,_⟩|⟨_,j,hj,_⟩
  · obtain ⟨_,_⟩ := mem_children hu
    omega
  obtain ⟨_,_⟩ := mem_children (cl_mem_children hj)
  omega



#print axioms LastRise.inner_at_cut
#print axioms InnerStart.cut
#print axioms HighBranch.at_match
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
