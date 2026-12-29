import Inverse.VaultReturnNestedBoundary

/-! # At the exposed end of a branch the earlier layer preserves its values -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def SameShift (P N : Mat) (x j d : Nat) (V U : T) :=
  (TRIO.le1 P x j → (valuation N).o (j+d) = sh V U ((valuation P).o j) ∧
    (valuation N).v (j+d) = shf V U ((valuation P).v j)) ∧
  (¬ TRIO.le1 P x j → (valuation N).o (j+d) = (valuation P).o j ∧
    (valuation N).v (j+d) = (valuation P).v j)

variable {N : Mat} {U : T}

theorem Structural.BranchExit.aligned (f : Structural.BranchExit N x i c) (hl : c+1 < N.length)
    (hs : standard N) (hv : Prior N) (hg : Good3 N (valuation N))
    (br : HighBranch N x b) (le : c+1 ≤ b) (hz : entry N 2 x = 0)
    (u : isOT U = true) (ge : (valuation N).v x ≤ U)
    (abs : Absorbs ((valuation N).v x) U) (lo : U < (valuation N).v i)
    (hn : CL N i ≠ []) (link : SameShift (N.take (c+1)) M x j d ((valuation N).v x) U)
    (path : Anc0 N i j) (nb : TNB N j) :
    ((valuation (N.take (c+1))).o j = (valuation N).o j →
      (valuation M).o (j+d) = (valuation N).o j) ∧
    ((valuation (N.take (c+1))).v j = (valuation N).v j →
      (valuation M).v (j+d) = (valuation N).v j) := by
  have ij := path.le
  have xi := (mem_children f.child).1
  have jc := f.bounded hl path
  have jl : j < (N.take (c+1)).length := by rw [List.length_take];omega
  by_cases g : TRIO.le1 (N.take (c+1)) x j
  · obtain ⟨o,v⟩ := link.1 g
    rw [o,v]
    rcases ge.eq_or_lt with eq|lt
    · subst U
      have high := guard_high hs hg ((take_guard hl.le (by omega : j < c+1)).mp g) (by omega)
      rw [same_sh u ((hv _ hl).1.1.ot_o _ jl)]
      refine ⟨id,fun e => ?_⟩
      rw [e,same_shf u (hg.ot_v _ (by omega)) high.le]
    obtain ⟨mid,top⟩ := br.high _ f.child (by omega)
    obtain ⟨k,A,ek⟩ := List.exists_cons_of_ne_nil hn
    have base := (extend hs hv hl.le (A:=[]) ((f.list_eq hl hs hv (.refl _)).trans ek)).choose_spec.2.2
    have fix := fixed_index hs hv hg hz f.child (by omega) top (by
      intro e
      have mem : k ∈ CL N i := by simp [ek]
      have cnt : Counted N i k := of_decide_eq_true (List.mem_filter.mp mem).2
      exact cnt.1 (bump_of_topped hs (cl_mem_children mem) e)) u lt abs lo
    rw [base] at fix
    have old : TNB (N.take (c+1)) j := by
      intro y h
      rw [par_take N 0 _ (by omega)] at h
      have := par_lt _ _ _ _ h
      rw [col_take N (by omega),bump_take N (by omega)]
      exact nb _ h
    obtain ⟨o',v'⟩ := still_in_branch f.child f.path hl hs hv hg br le hz u lt fix path old g
    exact ⟨fun e => (o' e).trans e,fun e => (v' e).trans e⟩
  obtain ⟨o,v⟩ := link.2 g
  exact ⟨fun e => o.trans e,fun e => v.trans e⟩


theorem StrictWindow.same_shift (start : StrictWindow M x b y t)
    (pos : 1 < u) (le : u ≤ t)
    (guard : TRIO.le1 M x (x+u-1)) (map : BranchStep M y i u ((valuation M).v y) ((valuation M).v i))
    (xj : x < j) (jl : j < x+u) (nb : TNB M j) :
    SameShift (M.take (x+u)) (M.take (i+u)) x j (i-x) ((valuation (M.take b)).v x) ((valuation M).v i) := by
  have := start.before
  have := start.rightLen
  obtain ⟨yi,link⟩ := map.explicit
  have mid : j+(y-x) < (M.take (y+u)).length := by rw [List.length_take];omega
  have g := (start.layer.prefix le).cut_guard xj.le jl
  obtain ⟨o,v⟩ := start.still _ pos le guard j xj.le jl nb
  unfold SameShift
  rw [show j+(i-x)=j+(y-x)+(i-y) by omega,start.same,← o,← v]
  exact ⟨fun gd => link.high _ (by omega) mid (g.mp gd),
    fun gd => link.low _ (by omega) mid (mt g.mpr gd)⟩


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

set_option maxHeartbeats 900000 in
theorem MiddleSlot.inner_impossible
    (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (f : MiddleSlot M x b i k a u m P w)
    (ex : BranchExit (M.take (x+u)) x (x+m) (x+q))
    (big : (valuation (M.take b)).v (x+q) ≤ (valuation (M.take (a+u))).v (a+q)) : False := by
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
  have br := f.next_high H hv h hh prev small start len last v ex big
  have next := (f.boundary H hv h hh prev small start len last v ex big).1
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
  have lo := lt.trans (f.above.trans_eq f.level.symm)
  have open' := (f.inner_block H hv h hh prev small start len last v).1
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
  rw [show x+m+(i-x)=i+m by omega,← f.target] at result
  exact f.low.not_ge result


theorem BeforeCut.inner_impossible
    (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (front : kids (M.take b) x = B ++ Q)
    (bad : BeforeCut M i k a u P w) : False := by
  have middle := bad.inner_middle H hv ht h hh prev small start len front last v
  obtain ⟨m,f⟩ := middle.inner_align H hv h hh prev small start len front last v
  obtain ⟨q,ex,big⟩ := f.inner_exit H hv h hh prev small start len last v
  exact f.inner_impossible H hv ht h hh prev small start len last v ex big

def NestedOldCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ x b y t, Before M p rk (rk true y) → rk true y < rk true n →
    Broad.BelowRank M rk (rk true y) → Broad.Sharp M rk (rk true y) →
    StrictWindow M x b y t → GuardedEnd M x b y t →
  ∀ Q e, HighPivot M rk y (kids (M.take b) x) Q e → succ ((valuation M).v y) < lev e →
  ∀ i k a L P w, LastRise M rk y (Q ++ [e]) i k a L P w →
  ∀ r s, InnerReplay M y i a r s → ∀ u, u = min t s → InnerEnd M y i a r u P →
    LayerGap M x a u → InnerOld M a u P w →
  ∀ m E, InnerSlot M x b y i k a u m E →
    (CL (M.take (a+u)) (a+m) = [] ∨
      StableSlot M x b i k a u m ∧
      (valuation (M.take (y+u))).v (y+m) = (valuation (M.take b)).v (x+m)) → False

theorem complete_of_nested_old (solve : NestedOldCases) : Complete := by
  apply complete_of_inner_slots
  intro M p H hv ht safe rk n h hh x b y t prev small lower sharp start end' Q e pivot gt i k a L P w last r s rep u cut v alt
  rcases alt with before|⟨gap,old,m,E,slot,cases⟩
  · obtain ⟨R,front⟩ := pivot.front
    exact before.inner_impossible H hv ht h hh prev small start (by omega) last v front
  exact solve M p H hv ht safe rk n h hh x b y t prev small lower sharp start end' Q e pivot gt i k a L P w last r s rep u cut v
    gap old m E slot cases

#print axioms BeforeCut.inner_impossible
#print axioms complete_of_nested_old
#print axioms MiddleSlot.inner_impossible
#print axioms Structural.BranchExit.aligned
#print axioms StrictWindow.same_shift
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
