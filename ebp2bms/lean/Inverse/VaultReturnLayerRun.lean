import Inverse.VaultReturnLateHigh

/-! # Propagation through triples with an intermediate evaluation -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}

variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


structure LayerRun (M : Mat) (x b y k a u m : Nat) : Prop where
  child : x+m ∈ children M x
  inside : m < u
  before : m+2 < u → Triple M (x+m) → x+m < k
  high : (valuation M).v a < (valuation (M.take b)).v (x+m)
  move : shf ((valuation M).v y) ((valuation M).v a) ((valuation (M.take (y+u))).v (y+m)) ≠
    (valuation (M.take (y+u))).v (y+m)
  big : (valuation (M.take b)).v (x+m) ≤
    shf ((valuation M).v y) ((valuation M).v a) ((valuation (M.take (y+u))).v (y+m))

set_option maxHeartbeats 800000 in
theorem LayerRun.step (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (start : StrictWindow M x b y t) (len : u ≤ t) (pos : 1 < u)
    (late : LateHigh M x b a k) (ot : isOT ((valuation M).v a) = true)
    (lt : (valuation M).v y < (valuation M).v a)
    (ab : Absorbs ((valuation M).v y) ((valuation M).v a))
    (run : LayerRun M x b y k a u m) :
    LayerRun M x b y k a u (m+3) := by
  have hs := H.std
  have := start.before
  have := start.len
  have := start.rightLen
  have := run.inside
  have bl := start.size
  have good := (hv _ bl).1.1
  have yl : y+u < M.length := by omega
  have old := (hv _ yl).1.1
  have st := Sibling.take (i:=y+u) hs
  have change (j) (ch : j ∈ children M x) (jl : j < b)
      (mid : entry M 1 x < entry M 1 j) (top : entry M 2 j = 1)
      (high : (valuation M).v a < (valuation (M.take b)).v j) :
      LevelGap ((valuation M).v y) ((valuation M).v a) ((valuation (M.take b)).v j) := by
    rw [← start.same] at lt ab ⊢
    apply level_gap (Sibling.take hs) good _ _ _ lt.le (fun _ _ _ => rfl) ab high
    · rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true jl⟩
    · rw [entry_take M 1 (by omega),entry_take M 1 jl];exact mid
    rw [entry_take M 2 jl,top]
  have hc := run.child
  have := (mem_children hc).1
  obtain ⟨mid,bot⟩ := start.left.high _ hc (by omega)
  have gap := change _ hc (by omega) (by omega) bot run.high
  have peer := (start.layer.child_iff hs (by omega : m < t)).mp hc
  obtain ⟨md,tp⟩ := start.right.high _ peer (by omega)
  have ch : y+m ∈ children (M.take (y+u)) y := by
    rw [children_take,List.mem_filter];exact ⟨peer,decide_eq_true (by omega)⟩
  have hi : entry (M.take (y+u)) 1 y < entry (M.take (y+u)) 1 (y+m) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  have top : entry (M.take (y+u)) 2 (y+m) = 1 := by rw [entry_take M 2 (by omega),tp]
  have root := start.root hs hv pos len
  have low := (start.bound _ pos len (x+m) (by omega) (by omega) (by
    intro j hp he
    rw [(mem_children_iff.mp hc).2] at hp
    cases hp
    have := bump_e1 he
    omega)).2.2.2
  rw [show x+m+(y-x) = y+m by omega] at low
  have tr := gap.moving st old (anc0_to_take (anc_between start.right.path (y+u-1)
    (by omega) (by omega)) (by omega : y+u-1 < y+u)) (by rw [List.length_take];omega)
    (by rw [entry_take M 2 (by omega),start.bot]) ch hi top root ot lt low run.move run.big
  have := tr.size
  rw [List.length_take] at this
  have left := start.layer.triple hs (by omega) peer (by omega) tr.lift
  have full := left.take (by omega : x+m+2 < b)
  obtain ⟨above,eq⟩ := tr.value st old ch hi top
  rw [root] at above eq
  obtain ⟨gt,eq'⟩ := full.value (Sibling.take hs) good
    (show x+m ∈ children (M.take b) x by
      rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),bot])
  have vy := good.ot_v _ (by rw [List.length_take];omega : x < (M.take b).length)
  rw [start.same] at eq' vy
  have move := run.move
  have big := run.big
  rw [eq] at move big
  obtain ⟨moved,upper⟩ := moving_om vy ot (old.ot_v _ tr.size) (good.ot_v _ full.size)
    lt ab above (run.high.trans_eq eq') ((z_le _).trans_lt gt) move (eq'.symm.trans_le big)
  have next := left.next hs hc (anc_between start.active _ (by omega) (by omega)) (by omega)
  have pt : ExitPoint M x (x+m) (x+m+2) :=
    ⟨hc,(anc0_of_child left.bumpChild).trans (anc0_of_child left.grand),left.parent hc (by omega),
      (left.leaf hs).1⟩
  obtain ⟨le,jump,high⟩ := late.jump H hv ht bl start.zero pt (run.before (by omega) left) next
  have el := left_jump hs hv bl (by omega : x+m+2+1 < b) jump
  rw [el] at upper
  obtain ⟨_,nmid,ntop⟩ := high_jump_take hs hv bl start.zero pt.par pt.bot next (by omega)
    (start.same.trans_lt lt) (high.trans_eq el.symm)
  have ng := change _ next (by omega) nmid ntop high
  have more := ng.more st old tr ch hi root ot lt upper
  rw [List.length_take] at more
  have br : HighBranch M y (y+u-1) :=
    ⟨anc_between start.right.path _ (by omega) (by omega),fun _ h l => start.right.high _ h (by omega)⟩
  have jp := (tr.lift.guide hs peer br start.bot (by omega) (by omega)).2
  rw [left_jump hs hv yl (by omega : y+m+3 < y+u) jp] at moved upper
  refine ⟨next,by omega,fun before f => ?_,high,moved,upper⟩
  have f' := f.take (by omega : x+(m+3)+2 < b)
  exact f'.before_counted (d:=x+m+2) (Sibling.take hs) late.mem le
    (by rw [upg_take M (by omega)];exact jump) (by rw [List.length_take];omega)

theorem LayerRun.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (start : StrictWindow M x b y t) (len : u ≤ t) (pos : 1 < u)
    (late : LateHigh M x b a k) (ot : isOT ((valuation M).v a) = true)
    (lt : (valuation M).v y < (valuation M).v a)
    (ab : Absorbs ((valuation M).v y) ((valuation M).v a))
    (run : LayerRun M x b y k a u m) : False := by
  have steps : ∀ j, LayerRun M x b y k a u (m+3*j) := by
    intro j
    induction j with
    | zero => simpa using run
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.step H hv ht start len pos late ot lt ab
  have := (steps u).inside
  omega



set_option maxHeartbeats 800000 in
theorem InnerSlot.bounds (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (st : StableSlot M x b i k a u m) :
    BranchBounds M x b a u m := by
  have hs := H.std
  have := start.before
  have := start.len
  have := start.size
  have := start.rightLen
  have := slot.inside
  have := v.before
  have := gap.room
  have := v.long
  have ch : x+m ∈ Ytosk.children (M.take (x+u)) x := by
    rw [children_take,List.mem_filter];exact ⟨slot.children.1,decide_eq_true (by omega)⟩
  have fixed := (index_fixed hs hv gap.room.le st.right).symm.trans (st.target.trans st.short.symm)
  apply v.bounds hs hv h small start len last ch fixed
  intro q ex move
  by_contra! big
  have f := slot.shared H hv h small start len last v st le_rfl slot.inside st.left
  have next := (f.boundary H hv h hh prev small start len last v ex big).1
  have early := slot.early H hv h small last v hh gap ex next
  have hr := (last.path.move last.toVisit).rank.trans_lt small
  have sa := (h.rank _ last.size).1.trans hr
  have lt := (last.path.absorbs H h hh prev small start.bot).2.1.trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' sa)
  rcases slot.split hs hv safe start len lt front last v with low|⟨j,late,high⟩
  · exact low.not_ge (f.compare H hv ht h hh prev small start len last v ex big early)
  obtain ⟨_,_,path,par,zero,_⟩ := ex.span
  have pt : ExitPoint M x (x+m) (x+q) := ⟨slot.children.1,path,par,zero⟩
  obtain ⟨le,jump,above⟩ := high.jump H hv ht start.size start.zero pt late next
  have map := (v.maps hs hv h small start.toInnerStart len last v.long le_rfl).2
  have target := gap.toLayer.exit hs (start.structural v.long len map) ex
  have jump' := (target.span.2.2.2.2.2 (by omega) (by omega)).2
  rw [left_jump hs hv (by omega : x+u < M.length) (by omega) jump,
    left_jump hs hv gap.room (by omega) jump'] at move
  rw [left_jump hs hv start.size (by omega) jump,left_jump hs hv gap.room (by omega) jump'] at big
  have peer := (start.layer.child_iff hs (by omega : q+1 < t)).mp next
  have md := (start.right.high _ peer (by omega)).1
  have gd := le1_par1_up (le1_self (by omega)) (par1_of_child (mem_children_iff.mp peer).2
    (by omega)) (mem_children peer).2
  have copy := (map.explicit.2.high (y+(q+1)) (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega) (by omega)).mpr gd)).2
  rw [show y+(q+1)+(a-y)=a+q+1 by omega] at copy
  rw [copy] at big move
  have diff : shf ((valuation M).v y) ((valuation M).v a) ((valuation (M.take (y+u))).v (y+(q+1))) ≠
      (valuation (M.take (y+u))).v (y+(q+1)) := by
    intro eq
    apply (big.trans_eq eq).not_gt
    have nb : TNB (M.take (x+u)) (x+q+1) := by
      apply (nb_cut (by omega)).mpr
      intro c hp he
      rw [(mem_children_iff.mp next).2] at hp
      cases hp
      have := bump_e1 he
      have := (start.left.high _ next (by omega)).1
      omega
    have pair := (start.strict _ v.long len _ (anc0_of_child next) (by omega) nb).2
    rw [show x+q+1+(y-x)=y+(q+1) by omega] at pair
    exact pair.strict (fun e => move (eq.trans e))
  have run : LayerRun M x b y j a u (q+1) := by
    refine ⟨next,early,fun old tr => ?_,above,diff,big⟩
    exact (tr.take (by omega : x+(q+1)+2 < b)).before_counted (d:=x+q) (Sibling.take hs)
      high.mem le (by rw [upg_take M (by omega)];exact jump) (by rw [List.length_take];omega)
  exact run.impossible H hv ht start len v.long high (h.sub _ last.size sa) lt
    ((last.path.move last.toVisit).absorbs H h hh prev small start.bot).2.2


theorem InnerSlot.short_bounds (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (slot : InnerSlot M x b y i k a u m E)
    (st : StableSlot M x b i k a u m)
    (l : q ≤ u) (mq : m < q) (seen : CL (M.take (x+q)) (x+m) ≠ [])
    (active : Anc0 M (x+m) (x+q)) :
    BranchBounds M x b a q m := by
  have hs := H.std
  have := slot.pos
  have := start.len
  have := start.size
  have := start.before
  have := v.size
  have := v.before
  have pos : 1 < q := by omega
  have ch : x+m ∈ Ytosk.children (M.take (x+q)) x := by
    rw [children_take,List.mem_filter];exact ⟨slot.children.1,decide_eq_true (by omega)⟩
  have step := (v.maps hs hv h small start.toInnerStart len last pos l).2
  have same := (start.structural pos (l.trans len) step).cl (x+m) (by omega)
    (by rw [List.length_take];omega)
  rw [show x+m+(a-x)=a+m by omega] at same
  have right : CL (M.take (a+q)) (a+m) ≠ [] := by simp [same,seen]
  have eq := (index_fixed hs hv (by omega : a+q ≤ M.length) right).symm.trans st.target
  have short := (index_fixed hs hv (by omega : x+q ≤ M.length) seen).symm.trans
    ((index_fixed hs hv (by omega : x+u ≤ M.length) st.left).trans st.short)
  have sub := v.restrict hs hv pos l
  apply sub.bounds hs hv h small start (l.trans len) last ch (eq.trans short.symm)
  intro j ex _
  by_contra! bad
  have f := slot.shared H hv h small start len last v st l mq seen
  have next := (f.boundary H hv h hh prev small start (l.trans len) last sub ex bad).1
  have := ex.span.1
  have := ex.span.2.1
  exact not_anc_sib slot.children.1 next (by omega) (anc_between active _ (by omega) (by omega))

#print axioms InnerSlot.short_bounds
#print axioms InnerSlot.bounds
#print axioms LayerRun.impossible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
