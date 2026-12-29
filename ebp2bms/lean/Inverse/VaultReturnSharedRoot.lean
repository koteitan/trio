import Inverse.VaultReturnOriginStep

/-! # Comparing a stable branch through an earlier exit -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}

variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

structure SharedRoot (M : Mat) (x b i k a u m : Nat) : Prop where
  pos : 0 < m
  inside : m < u
  earlier : i+m < k
  counted : i+m ∈ CL M i
  seen : CL (M.take (x+u)) (x+m) ≠ []
  level : (valuation (M.take b)).v (x+m) = (valuation (M.take (i+u))).v (i+m)
  above : (valuation M).v a < (valuation (M.take b)).v (x+m)

theorem SharedRoot.transfer
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q)) :
    BranchExit (M.take (i+u)) i (i+m) (i+q) ∧
    (valuation (M.take b)).v (x+q) ≤
      shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q)) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1

  have layer := (start.layer.prefix len).join (v.start.layer yi il.le)
  have right := layer.exit hs (start.structural v.long len maps.1) ex
  have lt := par_lt _ _ _ _ right.par
  have map := (v.link_step hs hv h small start.toInnerStart len last).explicit.2
  have e := (map.high _ lt right.size
    (le1_par1_up (le1_self (lt.trans right.size)) right.par right.size)).2
  rw [show i+q+(a-i) = a+q by omega] at e
  exact ⟨right,big.trans_eq e⟩

theorem SharedRoot.exit_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m) (ex : BranchExit (M.take (i+u)) i (i+m) (i+q)) :
    i+q+1 ≤ k ∧ (valuation M).v a ≤ (valuation M).v (i+q) := by
  have ci := cl_mem_children f.counted
  have hk := cl_mem_children last.child
  have hi := (mem_children ci).1.trans (mem_children ci).2
  have := v.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have ru := (path_rank (prefix_rk H.std hv h.rank il.le) (ex.calls (Sibling.take H.std))).trans_lt
    (rank_at_child h f.counted)
  obtain ⟨_,eq,path,hp,zero,_⟩ := ex.span
  have hl := eq.trans il
  have gt := strict_guard h (le1_par1_up (le1_self hi) hp hl)
    (par_lt _ _ _ _ hp).ne' (ru.trans hr)
  have := par1_entry_lt hp
  have lt : i+q < k := by
    by_contra! hle
    exact not_anc_sib ci hk f.earlier.ne (anc_between path k f.earlier.le hle)
  refine ⟨lt,?_⟩
  have rk' := (h.rank _ (mem_children hk).2).1.trans (rank_at_child h last.child)
  have heart := last.heart
  rcases last.place with rfl|⟨ha,lev,top⟩
  · have := heart.mid
    rw [raised_one H h hk ((h.rank _ hi).1.trans hr) heart.bottom (by omega),
      add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans hr))]
    exact succ_le_of_lt gt
  have high : entry M 1 i < entry M 1 k := by have := heart.mid;omega
  obtain ⟨mid,bot⟩ := v.source.high _ ci (by have := f.inside;omega)
  rcases exit_next H.std ci mid bot heart.zero path hp zero hk f.earlier high top with
    jump|⟨child,_,jump⟩
  · rw [upgraded h hl (ru.trans hr) (by omega) zero jump]
    have := H.len
    have := f.inside
    exact (f.above.trans_eq f.level).le.trans ((prior_v_le H.std hv (by omega : i+m < i+u) (by omega : i+u ≤ p)
      (by omega)).trans ((grow H h hh (by omega : i+m < p)).2
        ((h.rank _ (mem_children ci).2).1.trans ((rank_at_child h f.counted).trans hr))))
  have rj := (((h.rank _ hl).2.2 (by omega)).2.1 zero _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) zero jump,last.value]
  rcases lt_or_eq_of_le (show i+q+1 ≤ k from lt) with l|eq
  · have ready : Ready M (valuation M) rk i :=
      ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
    exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
      (fun _ hx sm => hh _ hx (sm.trans hr)) child hk l high top rj rk'
  rw [eq]

theorem SharedRoot.boundary
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q)) :
    x+q+1 ∈ children M x ∧
    ((valuation M).v a < (valuation (M.take b)).v (x+q) → q+1 < u) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1
  obtain ⟨right,upper⟩ := f.transfer H hv h small start len last v ex big
  obtain ⟨lm,ql,path,par,bot,more⟩ := ex.span
  have ch := ex.child
  rw [children_take,List.mem_filter] at ch
  obtain ⟨_,ge,ab⟩ := last.path.absorbs H h hh prev small start.bot
  have ab' := ((last.path.move last.toVisit).absorbs H h hh prev small start.bot).2.2
  rw [← start.same] at ge ab ab'
  have after (j) (hj : j ∈ children M x) (jl : j < b) (mid : entry M 1 x < entry M 1 j)
      (top : entry M 2 j = 1) (eq : (valuation (M.take b)).v (x+q) = (valuation (M.take b)).v j)
      (high : (valuation M).v a < (valuation (M.take b)).v j) : q+1 < u := by
    have gap := level_gap (Sibling.take hs) (hv _ start.size).1.1
      (show j ∈ children (M.take b) x by
        rw [children_take,List.mem_filter];exact ⟨hj,decide_eq_true jl⟩)
      (by rw [entry_take M 1 (by omega),entry_take M 1 jl];omega)
      (by rw [entry_take M 2 jl,top]) lt.le ab ab' high
    have l := gap.next (Sibling.take hs) (hv _ il).1.1 right maps.1.1 vu lt (eq.ge.trans upper)
    rw [List.length_take] at l
    omega

  have next : x+q+1 ∈ children M x := by
    apply branch_boundary ch.1 path (anc_between start.active _ (by omega) (by omega)) (by omega)
    intro deep
    have pt : ExitPoint M x (x+m) (x+q) := ⟨ch.1,path,par,bot⟩
    obtain ⟨mid,top⟩ := start.left.high _ ch.1 (by omega)
    have jump := pt.jump hs start.zero mid top (by omega) deep
    have l := after (x+m) ch.1 (by omega) (by omega) top
      (left_jump hs hv start.size (by omega) jump) (by exact f.above)
    exact not_anc_sib ch.1 (more (by omega) (by omega)).1 (by omega) deep
  refine ⟨next,fun high => ?_⟩
  obtain ⟨jump,mid,top⟩ := high_jump_take hs hv start.size start.zero par bot next
    (by omega) (ge.trans_lt lt) high
  have eq := left_jump hs hv start.size (by omega) jump
  exact after _ next (by omega) mid top eq (high.trans_eq eq)

theorem SharedRoot.ordered
    (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q)) :
    (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1

  obtain ⟨right,upper⟩ := f.transfer H hv h small start len last v ex big
  have prior : Before M p rk (rk true i) := fun nn lt => prev nn (lt.trans_le last.path.rank)
  obtain ⟨ck,bound⟩ := f.exit_floor H hv ht h hh prior sm last v right
  by_contra! low
  have high := bound.trans_lt low
  have before := (f.boundary H hv h hh prev small start len last v ex big).2 high
  obtain ⟨hc,jump⟩ := right.span.2.2.2.2.2 (by omega) (by omega)
  obtain ⟨hc',jump'⟩ := ex.span.2.2.2.2.2 (by omega) (by omega)
  have ru := (path_rank (prefix_rk hs hv h.rank il.le) (right.calls (Sibling.take hs))).trans_lt
    (rank_at_child h f.counted)
  have pos := par1_entry_lt right.span.2.2.2.1
  have bot := right.span.2.2.2.2.1
  have hl : i+q < M.length := by omega
  have dec := (((h.rank _ hl).2.2 (by omega)).2.1 bot _ jump).trans ru
  rw [upgraded h hl (ru.trans sm) (by omega) bot jump] at low
  rw [left_jump hs hv il (by omega : i+q+1 < i+u) jump] at upper
  rw [left_jump hs hv start.size (by omega : x+q+1 < b) jump'] at low high upper
  have run : TripleRun M rk x b i k a u (q+1) :=
    ⟨hc',hc,before,fun e => e.before_counted hs last.child ck jump hl,dec,low,high,upper⟩
  obtain ⟨_,ge,ab⟩ := last.path.absorbs H h hh prev small start.bot
  have ab' := ((last.path.move last.toVisit).absorbs H h hh prev small start.bot).2.2
  rw [← start.same] at ge ab ab'
  exact run.inner_impossible H hv ht h hh prior sm last v start len yi ge ab ab'

theorem SharedRoot.compare
    (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : SharedRoot M x b i k a u m)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q))
    (early : q+1 < u) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  have hs := H.std
  have := start.before
  have := start.size
  have := start.len
  have := last.heart.before
  have := v.size
  have := v.long
  have := v.before
  have := f.inside
  have := f.pos
  have sm := last.path.rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have vu := h.sub _ last.size sa
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have il : i+u < M.length := by omega
  have maps := v.maps hs hv h small start.toInnerStart len last v.long le_rfl
  have yi := maps.1.explicit.1

  obtain ⟨le,ql,path,par,bot,_⟩ := ex.span
  have cl := ex.child
  rw [children_take,List.mem_filter] at cl
  have pos : 1 < q+1 := by omega
  have pre : q+1 ≤ u := by omega
  have before := pre.trans len
  have sync := (v.maps hs hv h small start.toInnerStart len last pos pre).1
  have layer := (start.layer.prefix len).join (v.start.layer yi il.le)
  have structural := start.structural pos before sync
  have st := Sibling.take (i:=b) hs
  have good := (hv b start.size).1.1
  have prior := prior_part hv b
  have next := (f.boundary H hv h hh prev small start len last v ex big).1
  have br : HighBranch M x (x+q+1) :=
    ⟨anc0_of_child next, fun _ hc l => start.left.high _ hc (by omega)⟩
  have left : Structural.BranchExit (M.take b) x (x+m) (x+q) := by
    refine ⟨?_,anc0_to_take path (by omega),?_⟩ <;> rw [children_take,List.mem_filter]
    · exact ⟨cl.1,decide_eq_true (by omega)⟩
    exact ⟨next,decide_eq_true (by omega)⟩
  have lt' : x+q+1 < (M.take b).length := by rw [List.length_take];omega
  have eq : (M.take b).take (x+q+1) = M.take (x+(q+1)) := by
    rw [List.take_take,min_eq_left (by omega)];rfl
  have root : (valuation ((M.take b).take (x+q+1))).v x = (valuation (M.take b)).v x :=
    read_prefix st prior (by omega : x+q < x+q+1) (by omega) lt'.le (.inl (by
      rw [par_take _ 1 _ (by omega),par_take M 1 _ (by omega),par]))
  have sz : i+(q+1) < M.length := by omega
  have shift : x+(i-x)=i := by omega
  have order := f.ordered H hv ht h hh prev small start len last v ex big
  have base := (last.path.absorbs H h hh prev small start.bot)
  obtain ⟨_,ge,ab⟩ := base
  rw [← start.same] at ge ab
  have oi := h.sub _ (last.heart.before.trans last.size)
    ((h.rank _ (last.heart.before.trans last.size)).1.trans sm)
  have lo := lt.trans f.above
  have open' := f.seen
  obtain ⟨R,row⟩ := short_cl hs hv (by omega : x+u ≤ b) start.size.le (x+m)
  have hn : CL (M.take b) (x+m) ≠ [] := by rw [row];simp [open']
  have mem := f.counted
  have guard : TRIO.le1 M x (x+(q+1)-1) := by
    rw [← Nat.add_assoc,Nat.add_sub_cancel]
    exact le1_par1_up (le1_self (by omega)) par (by omega)
  have link : Structural.BranchBound (M.take b) M x (x+m) (x+q) (i-x) := by
    refine ⟨st,prior,good,hs,hv,left,lt',by omega,?_,root,by rwa [shift],?_,?_,?_⟩
    · rw [eq,show x+q+1+(i-x)=i+(q+1) by omega,shift,start.same]
      exact structural
    · rwa [show x+q+(i-x)=i+q by omega]
    · intro j path' nb
      have jl := left.bounded lt' path'
      have := path'.le
      have localMap := start.same_shift pos before guard sync (by omega : x < j) (by omega)
        ((nb_cut (by omega)).mp nb)
      rw [show x+q+1+(i-x)=i+(q+1) by omega]
      exact left.aligned lt' st prior good (br.take (by omega : x+q+1 < b)) le_rfl
        (by rw [entry_take M 2 (by omega),start.zero]) oi ge ab lo hn (by rw [eq];exact localMap) path' nb
    intro j k path' lt le hp gt
    exact layer.rise_child hs (by omega) ((Nat.le_add_right _ _).trans path'.le) lt (by omega) hp gt
  have nb : TNB (M.take b) (x+m) := by
    intro j hp e
    rw [(mem_children_iff.mp left.child).2] at hp;cases hp
    obtain ⟨mid,_⟩ := (br.take (by omega : x+q+1 < b)).high _ left.child (by omega)
    have := bump_e1 e
    omega
  have dec := (rank_at_child h mem).trans sm
  rw [← show x+m+(i-x)=i+m by omega] at dec
  have result := link.compare H h hh hn nb dec
  rw [show x+m+(i-x)=i+m by omega] at result
  exact result

theorem InnerEnd.restrict (hs : standard M) (hv : Prior M) (v : InnerEnd M y i a r u P)
    (pos : 1 < q) (le : q ≤ u) : InnerEnd M y i a r q P := by
  have := v.before
  have := v.size
  refine ⟨pos,v.before,by omega,fun _ h => v.start _ (h.trans_le le),
    fun _ h => v.finish _ (h.trans_le le),fun _ h => v.link _ (h.trans_le le),v.ge,
    fun _ gt l => v.prior _ gt (l.trans le),fun _ gt l => v.rows _ gt (l.trans le),
    le_trans ?_ v.bound,v.fixed,⟨anc_between v.source.path _ (by omega) (by omega),
      fun _ ch l => v.source.high _ ch (by omega)⟩,⟨anc_between v.target.path _ (by omega) (by omega),
      fun _ ch l => v.target.high _ ch (by omega)⟩⟩
  obtain ⟨R,er⟩ := short_cl hs hv (by omega : y+q ≤ y+u) (by omega) y
  simp [Divergence.kids,er]

theorem InnerSlot.shared (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (slot : InnerSlot M x b y i k a u m E) (st : StableSlot M x b i k a u m)
    (l : q ≤ u) (mq : m < q) (seen : CL (M.take (x+q)) (x+m) ≠ []) :
    SharedRoot M x b i k a q m := by
  have := slot.pos
  have := start.before
  have := start.rightLen
  have := v.size
  have := last.heart.before
  have step := (v.maps H.std hv h small start.toInnerStart len last (by omega) l).1
  have := step.explicit.1
  have eq := (start.structural (by omega) (l.trans len) step).cl (x+m) (by omega)
    (by rw [List.length_take];omega)
  rw [show x+m+(i-x)=i+m by omega] at eq
  have ne : CL (M.take (i+q)) (i+m) ≠ [] := by rw [eq];simp [seen]
  exact ⟨slot.pos,mq,st.before,slot.first,seen,st.source.symm.trans (index_fixed H.std hv (by omega) ne),st.above⟩

theorem LayerGap.end_quiet (hs : standard M) (gap : LayerGap M x a (q+1))
    (left : x+(q+1) ∈ children M x) (hp : par M 1 (a+q) = some a)
    (zero : entry M 2 a = 0) : upg M (a+q) = none := by
  cases e : upg M (a+q) with
  | none => rfl
  | some j =>
    obtain ⟨i,hp',hq,col',cases⟩ := upg_spec e
    rw [hp] at hp'
    obtain rfl := Option.some.inj hp'
    rcases cases with rfl|⟨ha,hb⟩
    · have := gap.room
      have child : a+(q+1) ∈ children M a := mem_children_iff.mpr
        ⟨gap.room,par0_of_upgshape hq (e0_of_col col')⟩
      exact ((gap.direct_drop hs left (anc0_of_child child)).2
        ⟨par1_entry_lt hq,(e2_of_col col').trans (by rw [zero])⟩).elim
    have less := upg_climb_e0 e (by omega)
    have := e0_of_col col'
    have dep := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have := gap.last
    simp only [← Nat.add_assoc] at this dep
    omega

theorem InnerSlot.early (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (slot : InnerSlot M x b y i k a u m E)
    (hh : Earlier M (valuation M) rk n) (gap : LayerGap M x a u)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (next : x+q+1 ∈ Ytosk.children M x) : q+1 < u := by
  have := ex.span.2.1
  have := slot.inside
  have := slot.pos
  by_contra! bad
  obtain rfl : u = q+1 := by omega
  have hp := (gap.toLayer.parent_iff H.std (by omega : q < q+1) (k:=0)).mp ex.span.2.2.2.1
  have stop := gap.end_quiet H.std next hp last.heart.bottom
  have closed (j) (lo : a < j) (hi : j < a+(q+1)) (path : Anc0 M j (a+(q+1))) : False := by
    have act := (anc_between v.target.path j lo.le (by omega)).trans path
    have ch := (gap.direct_drop H.std next act).1
    exact lo.not_ge (anc0_par path hi.ne (mem_children_iff.mp ch).2).le
  have sm := (rank_at_child h slot.second).trans (last.smaller.trans (last.path.rank.trans_lt small))
  exact slot.inc.ne (quiet_interval H hv h hh gap.room closed
    (by rw [show a+(q+1)-1=a+q by omega,stop]) (by omega) (by omega) sm)

#print axioms InnerSlot.early
#print axioms InnerSlot.shared
#print axioms InnerEnd.restrict
#print axioms SharedRoot.compare
#print axioms SharedRoot.boundary
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
