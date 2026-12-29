import Inverse.VaultReturnNestedSlot

/-! # Transport a root reference to the source of the final rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem Layer.exit {V U : T} (hs : standard M) (g : Layer M x i u)
    (link : Structural.BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q)) :
    BranchExit (M.take (i+u)) i (i+m) (i+q) := by
  obtain ⟨le,lt,path,hp,bot,next⟩ := ex.span
  have := g.size
  have := g.before
  have ch := ex.child
  have := (mem_children ch).1
  rw [children_take,List.mem_filter] at ch
  have right := (g.child_iff hs (by omega : m < u)).mp ch.1
  refine ⟨by rw [children_take,List.mem_filter];exact ⟨right,decide_eq_true (by omega)⟩,
    anc0_to_take ((g.anc (by omega : q < u) (by omega : m ≤ q)).mp path) (by omega),?_,?_,
    by rw [List.length_take];omega,?_⟩
  · rw [par_take M 1 _ (by omega)]
    exact (g.parent_iff hs (by omega : q < u) (k:=0)).mp hp
  · rw [entry_take M 2 (by omega),g.bot q (by omega),bot]
  rcases ex.out with e|⟨hc,jump⟩
  · rw [List.length_take] at e
    exact .inl (by rw [List.length_take];omega)
  right
  have := (mem_children hc).2
  rw [List.length_take] at this
  have mapped := (g.child_iff hs (by omega : q+1 < u)).mp (next (by omega) (by omega)).1
  have jump' := link.jump _ (by omega) ex.size _ (by omega) jump
  rw [show x+q+(i-x)=i+q by omega,show x+q+1+(i-x)=i+q+1 by omega] at jump'
  exact ⟨by rw [children_take,List.mem_filter];exact ⟨mapped,decide_eq_true (by omega)⟩,jump'⟩

theorem MiddleSlot.transfer
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w)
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

theorem MiddleSlot.exit_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w) (ex : BranchExit (M.take (i+u)) i (i+m) (i+q)) :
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
    exact f.above.le.trans ((prior_v_le H.std hv (by omega : i+m < i+u) (by omega : i+u ≤ p)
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








theorem MiddleSlot.boundary
    (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w)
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
      (left_jump hs hv start.size (by omega) jump) (by rw [f.level];exact f.above)
    exact not_anc_sib ch.1 (more (by omega) (by omega)).1 (by omega) deep
  refine ⟨next,fun high => ?_⟩
  obtain ⟨jump,mid,top⟩ := high_jump_take hs hv start.size start.zero par bot next
    (by omega) (ge.trans_lt lt) high
  have eq := left_jump hs hv start.size (by omega) jump
  exact after _ next (by omega) mid top eq (high.trans_eq eq)

theorem MiddleSlot.ordered
    (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w)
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

#print axioms MiddleSlot.ordered
#print axioms MiddleSlot.transfer
#print axioms MiddleSlot.exit_floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
