import Inverse.VaultReturnInnerVisible

/-! # Transport the guard at the first bottom-zero child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

def ZeroEnd (M : Mat) (x b y t : Nat) : Prop :=
  ∀ m, FirstZero M x (x+m) (x+t) →
    entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y →
    ∃ k, TRIO.le1 M k y ∧ entry M 1 (y+t) ≤ entry M 1 k ∧
      (valuation M).v k < (valuation (M.take b)).v (x+t)

theorem ActivePath.ZeroNode.zero_end (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l z') :
    ZeroEnd M (d+s+z') (d+t+1) (a+z') (u-z') := by
  have := cur.old
  have := cnt.frame.size
  have := cnt.frame.len
  intro e op dep
  rw [show d+s+z'+(u-z')=d+s+u by omega] at op dep ⊢
  rw [show a+z'+(u-z')=a+u by omega] at dep ⊢
  rw [Nat.add_assoc (d+s)] at op
  have := op.old
  obtain ⟨leaf,bot,_⟩ := op.leaf
  have depth := gap.same.depth cur.old
  have := v.finish.depth
  have inner := (gap.layer v.finish.before.le).carry (by omega) (by omega : z'+e < u)
    (anc0_of_child leaf)
  have peer := direct_peer H.std gap (by omega : z'+e < u) leaf inner
  obtain ⟨b,gd,_,high,lt⟩ := ActivePath.CountedSpan.grand_guard H hv ht h hh ctx rise eq last v
    gap slot cnt cur.bridge cur.path op.child (by omega) op.bot leaf bot peer
  exact ⟨b,gd,high,lt⟩

theorem ZeroEnd.low
    (start : StrictWindow M x b y t) (end' : ZeroEnd M x b y t)
    (fit : Fit M y a r s) (cut : u = min t s)
    (f : FirstZero M x (x+m) (x+u)) (room : a+u < M.length)
    (dep : entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a)
    (exactCut : u = t) :
    ∃ k, TRIO.le1 M k y ∧ entry M 1 (a+u) ≤ entry M 1 k ∧
      (valuation M).v k < (valuation (M.take b)).v (x+u) := by
  rw [exactCut] at cut f room dep ⊢
  have := start.len
  have := start.size
  have := start.long
  have := start.gap.last
  have := fit.depth
  obtain ⟨l,alt⟩ := fit.next_col (by omega : t ≤ s) room
  have same : entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y := by omega
  obtain ⟨k,gd,hk,lt⟩ := end' m f same
  refine ⟨k,gd,le_trans ?_ hk,lt⟩
  have le := alt (by omega)
  obtain ⟨_,zero,mid⟩ := f.leaf
  have := f.high
  have drop := start.gap.drop same 0 (by omega) start.active
  simp only [Nat.add_zero] at drop
  have ng : ¬ TRIO.le1 M y (y+t) := by
    intro g
    have := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) (by omega)
    omega
  rwa [if_neg ng,Nat.add_zero] at le




theorem VisiblePair.layer_drop (hs : standard M) (f : VisiblePair M x a y u m)
    (gap : LayerGap M x a u) :
    a+u ∈ children M (a+m) ∧ entry M 2 (a+u) = 0 ∧
    entry M 1 (a+u) ≤ entry M 1 a ∧
    entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a := by
  have := gap.before
  have := gap.last
  have := f.left.old
  have := gap.room
  obtain ⟨leaf,zero,le⟩ := f.left.leaf
  have path := f.path
  obtain ⟨b,hb,hp⟩ := child_toward path (by omega) gap.room
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp hb).2

  have := gap.depth m (by omega)
  obtain rfl : b = a+u := by
    by_contra ne'
    have := anc0_e0_lt hp ne'
    omega
  have eq : entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a := by omega
  have := gap.drop eq m (by omega) (anc0_of_child leaf)
  have := f.high
  have := f.top
  exact ⟨hb,of_not_not (fun h => by have := J _ _ h (mem_children_iff.mp hb).2;omega),by omega,eq⟩


theorem VisiblePair.layer_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true a)) (hr : rk true a < rk true n)
    (f : VisiblePair M x a y u m) (gap : LayerGap M x a u)
    (hy : x+u < y) (hl : y < M.length)
    (guard : TRIO.le1 M b a) (low : entry M 1 (a+u) ≤ entry M 1 b) :
    (valuation (M.take y)).v (x+u) ≤ (valuation M).v b := by
  have := gap.before
  have := gap.room
  have := f.high
  have := f.left.old
  have hv' := f.full
  have right := show FirstZero M a (a+m) (a+u) from by
    obtain ⟨leaf,bot,lo,_⟩ := f.layer_drop H.std gap
    exact ⟨f.child,by omega,f.high,f.top,
      empty_top (Sibling.take H.std) (by rw [entry_take M 2 (by omega),f.top]) f.empty,
      leaf,bot,by omega⟩
  have right_rank := rank_at_child h f.counted
  have sm := right_rank.trans hr
  have hc := (mem_children f.child).2
  have gp := le1_par1_up guard (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) hc
  have small : (valuation M).v b < (valuation M).v (a+m) := by
    have := (row_one guard).le
    have := (mem_children f.child).1
    exact strict_guard h gp (by omega) ((h.rank _ hc).1.trans sm)
  obtain ⟨leaf,_,le,_⟩ := f.layer_drop H.std gap
  obtain ⟨L,eq⟩ := right.first H.std
  have bound (k) (hk : k ∈ CL M (a+m)) : (valuation M).v k ≤ (valuation M).v b := by
    have lo : a+u ≤ k := by
      have ord := cl_sorted M (a+m)
      rw [eq] at hk ord
      rcases List.mem_cons.mp hk with rfl|mem
      · exact le_rfl
      exact ((List.pairwise_cons.mp ord).1 k mem).le
    have child := cl_mem_children hk
    have := child_mid H.std leaf child lo
    exact child_ceiling H h hh (fun nn sl => prev nn (sl.trans right_rank)) gp child
      ((h.rank _ (mem_children child).2).1.trans (rank_at_child h hk)) sm (by omega) (by omega)
  obtain ⟨lf,bot,_⟩ := f.left.leaf
  have st := Sibling.take (i:=y) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ hl).1.1
  have lo := counted_floor cons good (zero_take lf bot hy)
  have order := f.order
  rw [o_cl_eq cons good (by rw [List.length_take];omega : x+m < (M.take y).length),
    (output h hh hc sm).1] at order
  by_contra! lt
  apply order.not_gt
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨hv',lt_of_lt_of_le ?_ lo⟩
  unfold t2B
  change _ < step ((valuation M).v (a+m)) z ((valuation (M.take y)).v (x+u)) z z
  apply smaller (isOT_psi_zz (good.ot_v _ (by rw [List.length_take];omega)))
    _ (List.forall_mem_map.mpr (output h hh hc sm).2)
  intro s t mem
  obtain ⟨k,hk,e⟩ := List.mem_map.mp mem
  have ev := (output h hh (mem_children (cl_mem_children hk)).2 ((rank_at_child h hk).trans sm)).1
  rw [e] at ev
  have sub := (psi.inj ev).1.trans_le (bound k hk)
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (sub.trans_lt lt)),fun _ ge => ((sub.trans_lt small).not_ge ge).elim⟩





theorem InnerWindow.zero_copy (hs : standard M) (start : InnerWindow M x b y t)
    (pos : 1 < u) (lt : u < t) (f : FirstZero M x (x+m) (x+u)) :
    FirstZero M y (y+m) (y+u) := by
  have := start.before
  have := start.rightLen
  have := f.old
  have := f.high
  have := (mem_children f.child).1
  have ch := (start.layer.child_iff hs (by omega : m < t)).mp f.child
  obtain ⟨lf,bot,_⟩ := f.leaf
  have sub : y+u ∈ children M (y+m) := by
    have eq := (start.rows _ (by omega : 1 < u+1) lt).tree (x+m) (by omega) (by omega)
    have mem : x+u ∈ children (M.take (x+(u+1))) (x+m) := by
      rw [children_take,List.mem_filter];exact ⟨lf,decide_eq_true (by omega)⟩
    have next := List.mem_map_of_mem (f:=(· + (y-x))) mem
    dsimp only at next
    rw [← eq,show x+m+(y-x)=y+m by omega,show x+u+(y-x)=y+u by omega,
      children_take,List.mem_filter] at next
    exact next.1
  have top := (start.layer.bot m (by omega)).trans f.bot
  have g := le1_par1_up (le1_self (by omega))
    (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) (mem_children f.child).2
  have md := start.layer.along 0 m (by omega) g
  simp only [Nat.add_zero] at md
  refine ⟨ch,by omega,by omega,top,?_,sub,(start.layer.bot u lt).trans bot,
    (sInvXJ_std hs.1 hs.2).1.loc.2.1 _ _ top sub⟩
  have st := Sibling.take (i:=x+u) hs
  have nil := Walk.empty (sInvXJ_std st.1 st.2).1.toSInv
    (by rw [List.length_take];omega : x+m < (M.take (x+u)).length) f.top
  have eq := (start.rows _ pos lt.le).keys (x+m) (by omega) (by omega)
  rw [show x+m+(y-x)=y+m by omega,nil,List.map_nil] at eq
  exact empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),top]) eq


theorem InnerWindow.zero_le (start : InnerWindow M x b y t)
    (lt : u < t) (f : FirstZero M x (x+m) (x+u)) :
    (valuation (M.take (y+t))).v (y+u) ≤ (valuation (M.take b)).v (x+u) := by
  have := start.before
  have := start.len
  have := start.size
  have := start.long
  obtain ⟨_,bot,_⟩ := f.leaf
  have nb : TNB M (x+u) := by
    intro j _ he
    have := e2_of_col he
    change entry M 2 (x+u) = 1 at this
    omega
  have bound := (start.bound _ start.long le_rfl (x+u) (by omega) (by omega) nb).2.2.2
  rwa [show x+u+(y-x)=y+u by omega] at bound

theorem VisiblePair.inner_drop (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : ZeroEnd M x b y t)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (long : 1 < u)
    (gap : LayerGap M x a u)
    (f : VisiblePair M x a b u m) :
    u < t ∧ u = s ∧ FirstZero M y (y+m) (y+u) ∧
    entry M 1 (y+u) = entry M 1 y + 1 ∧ entry M 1 y < entry M 1 (a+u) ∧
    entry M 0 (a+u) = entry M 0 a + 2 := by
  have := start.len
  have := start.size
  have := start.rightLen
  have := gap.room
  have all := last.path.move last.toVisit
  have prior : Before M p rk (rk true a) := fun nn lt => prev nn (lt.trans_le all.rank)
  have hr := all.rank.trans_lt small
  obtain ⟨ch,_,_,dep⟩ := f.layer_drop H.std gap
  have oppose (c) (gd : TRIO.le1 M c y) (mid : entry M 1 (a+u) ≤ entry M 1 c)
      (lo : (valuation M).v c < (valuation (M.take b)).v (x+u)) : False := by
    obtain ⟨e,g,em,ev⟩ := all.guard_from gd
    exact lo.not_ge ((f.layer_bound H hv h hh prior hr gap (by omega) start.size g
      (mid.trans_eq em.symm)).trans_eq ev)
  have lt : u < t := by
    by_contra! le
    obtain ⟨c,gd,mid,lo⟩ := end'.low start rep.final.toFit cut f.left gap.room dep (by omega)
    exact oppose c gd mid lo
  have ys : u = s := by omega
  have op := start.zero_copy H.std long lt f.left
  obtain ⟨leaf,zero,le⟩ := op.leaf
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp f.child).2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp op.child).2
  have := op.high
  have := rep.final.depth
  have inc : entry M 1 (y+u) ≤ entry M 1 (a+u) := by
    by_contra! bad
    obtain ⟨c,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (y+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have gd := guard_below op.child (guard_below leaf
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
        (mem_children leaf).2) (par_lt _ _ _ _ hp).ne)
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp op.bot)
    exact oppose c gd (by omega) ((strict_ancestor H.std hv (by omega : y+u < y+t)
      start.rightLen hp).trans_le (start.zero_le lt f.left))
  have g : HeartGap M y a (r+1) u := by
    rw [ys]
    exact rep.final.stop.resolve_left (by omega)
  have hd := g.drop
  rw [entry_col M (a+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  have gd : TRIO.le1 M y (y+u) := by
    by_contra ng
    rw [if_neg ng] at hd
    omega
  have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (by omega)
  exact ⟨lt,ys,op,by omega,by omega,by omega⟩




#print axioms VisiblePair.inner_drop
#print axioms VisiblePair.layer_bound
#print axioms InnerWindow.zero_copy
#print axioms ZeroEnd.low
#print axioms ActivePath.ZeroNode.zero_end
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
