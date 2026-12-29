import Inverse.VaultReturnLayerBump

/-! # Shorter prefixes below a maximal active node -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

theorem more (hs : standard M) (gap : LayerGap M x a u)
    (size : x+u < M.length) (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (high : FirstHigh M (a+z')) : z'+1 < u := by
  have := cur.old
  have := gap.room
  by_contra! le
  have old := cur.old
  have path := cur.active
  rw [show x+u=x+z'+1 by omega] at path
  have hl : x+z'+1 < M.length := by omega
  have ch := cl_mem_children (child_of_grand hs cur.left.here path hl)
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp high.child).2
  have := X.r1s _ _ (mem_children_iff.mp ch).2
  have := X.z2 (x+z'+1)
  have := high.mid
  have := high.top
  have := gap.depth _ old
  have dr := gap.drop (by rw [show x+u=x+z'+1 by omega,show a+u=a+z'+1 by omega];omega) z' old cur.active
  rw [show x+u=x+z'+1 by omega,show a+u=a+z'+1 by omega] at dr
  omega

theorem inner_start (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (pivot : HighPivot M rk (a+z') (kids (M.take b) (x+z')) Q E)
    (first : FirstHigh M (a+z')) :
    InnerStart M (x+z') b (a+z') (u-z') := by
  have := f.before
  have := f.len
  have := f.size
  have := f.gap.room
  have more := more hs f.gap (by omega) cur first
  obtain ⟨q,A,D,F,up,old,row⟩ := zero_row hs hv f bound cur more
  have left : kids (M.take b) (x+z') =
      A.map (valuation (M.take b)).o ++ (valuation (M.take b)).o (x+q)::D.map (valuation (M.take b)).o := by
    rw [Divergence.kids,row.left,List.map_append,List.map_cons]
  have right : kids M (a+z') =
      A.map (valuation (M.take b)).o ++ (valuation M).o (a+q)::F.map (valuation M).o := by
    rw [Divergence.kids,row.right,List.map_append,List.map_cons,row.same]
  have big := pivot.tall_slot left right
  obtain ⟨parent,mem⟩ := cur.mem
  have seen : x+q ∈ CL (M.take b) (x+z') := by simp [row.left]
  have gt : succ ((valuation (M.take b)).v (x+z')) < lev ((valuation (M.take b)).o (x+q)) := by
    have ot := (hv _ f.size).1.1.ot_v _ (mem_children (cl_mem_children mem)).2
    rw [← cur.bridge.same] at big
    obtain ⟨W,eq,le⟩ := big
    rw [eq,← add_one_eq_succ ot]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le le)
  have top := (high_in_prefix hs hv safe f.size mem cur.left.here seen gt).2.1
  refine ⟨by omega,by omega,by omega,f.size,by omega,cur.left.here,cur.right.here,
    cur.bridge.same,⟨_,mem⟩,?_,?_,?_,?_⟩
  · rw [show x+z'+(u-z')=x+u by omega];exact cur.active
  · rw [show x+z'+(u-z')=x+u by omega]
    exact old_high_branch hs cur.left.here (anc_between cur.active _ (by omega) (by omega)) row.old top
  · rw [show a+z'+(u-z')=a+u by omega]
    apply old_high_branch hs cur.right.here _ row.peer ((f.gap.bot q old).trans top)
    rw [show a+u-1=a+(u-1) by omega]
    exact (f.gap.anc (by omega : u-1 < u) (by omega : z' ≤ u-1)).mp
      (anc_between cur.active _ (by omega) (by omega))
  intro j hj
  rw [show a+z'+(u-z')=a+u by omega,Divergence.kids,row.peer,List.length_map,List.length_append,
    List.length_map,List.length_singleton] at hj
  rw [left,right,List.take_append_of_le_length (by rw [List.length_map];omega),
    List.take_append_of_le_length (by rw [List.length_map];omega)]


theorem rowsAt {V U : T} (before : x ≤ y) (len : y+t ≤ M.length)
    (old : i < x)
    (map : Structural.BranchMap (M.take (x+t)) (M.take (y+t)) i (y-x) V U) :
    LayerRows M x y t := by
  constructor <;> intro c h l
  · exact map.cl c (by omega) (by rw [List.length_take];omega)
  · exact map.kids c (by omega) (by rw [List.length_take];omega)
  · exact map.bump c (by omega) (by rw [List.length_take];omega)
  intro e he
  exact map.jump c (by omega) (by rw [List.length_take];omega) e (by omega)


theorem Core.seen (hs : standard M) (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z') (before : z' < q) :
    CL (M.take (x+q)) (x+m) ≠ [] := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ f.seen
  have top := (f.source.high _ f.left (by omega)).2
  obtain ⟨ch,len,zero⟩ := old_zero hs top hj
  have := cur.path.le
  have := cur.left.here
  have ne : x+m ≠ x+z' := by intro e;rw [e] at top;omega
  apply List.ne_nil_of_mem (zero_take ch zero _)
  by_contra! late
  have edge := anc_between cur.active j (by omega) len.le
  have := (anc0_par edge (by omega) (mem_children_iff.mp ch).2).le
  omega

theorem Core.short (hs : standard M) (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z') (before : z' < q) (le : q ≤ u) :
    BranchBounds M x b a q m := by
  have := cur.path.le
  exact c.shorter q le (by omega) (c.seen hs cur before)
    (cur.path.trans (anc_between cur.active _ (by omega) (by omega)))

end Layered


namespace Layered
theorem nonbump (hs : standard M) (layer : Layer M x y t)
    (pos : 0 < e) (old : e < t) (path : Anc0 M x (x+e)) (nb : TNB M (x+e)) :
    TNB M (y+e) := by
  have := layer.size
  have := layer.before
  obtain ⟨j,ch⟩ := parent_of_path path (by omega) (by omega)
  have := (anc0_par path (by omega) (mem_children_iff.mp ch).2).le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  have peer := child hs layer old ch
  intro j hp eq
  rw [(mem_children_iff.mp peer).2] at hp
  cases hp
  have := bump_e1 eq
  have := layer.weak _ _ old (anc0_of_child ch)
  have mid : entry M 1 (x+e) = entry M 1 (x+k) := by
    by_contra ne
    have := layer.along k e old (guard_child ch
      (le1_self ((mem_children ch).1.trans (mem_children ch).2)) (by omega))
    omega
  have top := (layer.bot _ old).symm.trans (show entry M 2 (y+e) = 1 from e2_of_col eq)
  apply nb _ (mem_children_iff.mp ch).2
  rw [entry_col M (x+e),top,mid,(sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp ch).2]
  rfl

end Layered


namespace Layered

set_option maxHeartbeats 1500000 in
theorem Core.still (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (old : z'+1 < q) (le : q ≤ u)
    (step : BranchStep M y a q ((valuation M).v y) ((valuation M).v a))
    (guard : TRIO.le1 M (x+z') (x+q-1))
    (lo : z' ≤ e) (early : e < q) (nb : TNB M (x+e)) :
    (valuation (M.take (a+q))).o (a+e) = (valuation (M.take (x+q))).o (x+e) ∧
    (valuation (M.take (a+q))).v (a+e) = (valuation (M.take (x+q))).v (x+e) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  have := cur.path.le
  have := start.before
  have := start.rightLen
  have pos : 1 < q := by omega
  have hs' := le.trans len
  obtain ⟨ya,map⟩ := step.explicit
  have xl := start.still q pos hs' (guard_comp cur.left.guard guard)
  have path := cur.path.trans (row_one guard)
  have bottom := nonbump hs start.layer (by omega : 0 < e) (by omega)
    ((anc0_of_child f.left).trans (anc_between path _ (by omega) (by omega))) nb
  have same := xl (x+e) (by omega) (by omega) nb
  rw [show x+e+(y-x)=y+e by omega] at same
  have ch := (start.layer.child_iff hs (by omega : m < t)).mp f.left
  have my := (start.right.high _ ch (by omega)).1
  have mx := (f.source.high _ f.left (by omega)).1
  have good : TNB M (x+m) := by
    intro j hp eq
    rw [(mem_children_iff.mp f.left).2] at hp
    cases hp
    have := bump_e1 eq
    omega
  have oldX := (index_fixed hs hv (by omega : x+q ≤ M.length) (c.seen hs cur (by omega))).symm.trans
    ((index_fixed hs hv (by omega : x+u ≤ M.length) c.stable.left).trans c.stable.short)
  have oldY := (xl _ (by omega) (by omega) good).2
  rw [show x+m+(y-x)=y+m by omega,oldX] at oldY
  have oldA := (start.structural pos hs' step).cl (x+m) (by omega) (by rw [List.length_take];omega)
  rw [show x+m+(a-x)=a+m by omega] at oldA
  have seen : CL (M.take (a+q)) (a+m) ≠ [] := by simp [oldA,c.seen hs cur (by omega : z' < q)]
  have idx := (index_fixed hs hv (by omega : a+q ≤ M.length) seen).symm.trans c.stable.target
  have root := start.root hs hv pos hs'
  have gt := f.lt
  rw [start.same,← root] at gt
  rw [← root] at map
  have Y : y+m ∈ children (M.take (y+q)) y := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  have gd := guard_child Y (le1_self ((mem_children Y).1.trans (mem_children Y).2))
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
  have fix := (map.high _ (mem_children Y).1 (mem_children Y).2 gd).2
  rw [show y+m+(a-y)=a+m by omega] at fix
  have endPath : Anc0 M (y+m) (y+q-1) := by
    rw [show y+q-1=y+(q-1) by omega]
    apply (start.layer.anc (by omega : q-1 < t) (by omega : m ≤ q-1)).mp
    rwa [show x+(q-1)=x+q-1 by omega]
  have br : HighBranch M y (y+q-1) :=
    ⟨(anc0_of_child ch).trans endPath,fun _ ch' l => start.right.high _ ch' (by omega)⟩
  have avoid : par (M.take (y+q)) 1 (y+q-1) ≠ some y := by
    rw [par_take M 1 _ (by omega),show y+q-1=y+(q-1) by omega]
    intro hp
    have bad := (start.layer.parent_iff hs (by omega : q-1 < t) (k:=0)).mpr hp
    rw [show x+(q-1)=x+q-1 by omega,Nat.add_zero] at bad
    have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s bad
    have := cur.left.high
    have := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
    omega
  have al : a < M.length := by omega
  have result := BranchMap.still_below (Sibling.take hs) (hv _ (by omega)).1.1 (br.take (by omega))
    (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),start.bot]) Y
    (anc0_to_take endPath (by omega)) (.inl avoid) (h.sub _ al ((h.rank _ al).1.trans c.small))
    gt (fix.symm.trans (idx.trans oldY.symm)) map
    (anc0_to_take (anc_between endPath (y+e) (by omega) (by omega)) (by omega))
    (by rw [List.length_take];omega) ((nb_cut (by omega)).mpr bottom)
  rw [show y+e+(a-y)=a+e by omega] at result
  exact ⟨result.1.trans same.1,result.2.trans same.2⟩

end Layered


namespace Layered

theorem Core.window (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (maps : ∀ q, 1 < q → q ≤ u → BranchStep M y a q ((valuation M).v y) ((valuation M).v a))
    (init : InnerStart M (x+z') b (a+z') (u-z')) :
    StrictWindow M (x+z') b (a+z') (u-z') := by
  have f := c.frame
  have := cur.path.le
  have := (mem_children f.left).1
  have := f.before
  have := f.gap.room
  have := cur.old
  have gap := f.gap.slice cur.old
  refine ⟨⟨init,gap.toLayer,?_,?_,?_⟩,gap,?_⟩
  · intro q pos le
    have map := start.structural (by omega : 1 < z'+q) (by omega) (maps _ (by omega) (by omega))
    rw [← Nat.add_assoc,← Nat.add_assoc,show a-x = a+z'-(x+z') by omega] at map
    exact rowsAt (by omega) (by omega) (by omega) map
  · intro q pos le j lo hi nb
    rw [Nat.add_assoc,Nat.add_assoc a,show a+z'-(x+z')=a-x by omega]
    have path := cur.path.trans (anc_between cur.active j lo (by omega))
    have pair := c.short hs cur (by omega : z' < z'+q) (by omega) _ path
      (by omega) ((nb_cut (by omega)).mpr nb)
    exact ⟨pair.1.le,pair.1.upper,pair.2.le,pair.2.upper⟩
  · intro q pos le guard j lo hi nb
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
    rw [Nat.add_assoc] at guard
    rw [Nat.add_assoc a z' q,Nat.add_assoc x z' q,show x+e+(a+z'-(x+z'))=a+e by omega]
    exact c.still hs hv h start len cur (by omega) (by omega) (maps _ (by omega) (by omega))
      guard (by omega) (by omega) nb
  intro q pos le j path lt nb
  rw [Nat.add_zero] at path
  rw [Nat.add_assoc] at lt nb
  rw [Nat.add_assoc x,Nat.add_assoc a,show a+z'-(x+z')=a-x by omega]
  exact c.short hs cur (by omega) (by omega) _ (cur.path.trans path) lt nb

end Layered

#print axioms Layered.Core.window
#print axioms Layered.Core.still
#print axioms Layered.nonbump
#print axioms Layered.inner_start
#print axioms Layered.Core.short
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
