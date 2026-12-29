import Inverse.VaultReturnLayerGap

/-! # Strict bounds for all intermediate prefixes within the active child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem inner_exit_bound {U : T} (hs : standard M) (hv : Prior M)
    (zero : entry M 2 x = 0) (br : HighBranch M x (b-1))
    (len : t < b) (size : b < M.length) (ot : isOT U = true)
    (lt : (valuation (M.take b)).v x < U) (ab : Absorbs ((valuation (M.take b)).v x) U)
    (above : U < (valuation (M.take b)).v d) (active : Anc0 M d t)
    (ex : BranchExit (M.take t) x d q)
    (move : shf ((valuation (M.take b)).v x) U ((valuation (M.take t)).v q) ≠
      (valuation (M.take t)).v q) :
    shf ((valuation (M.take b)).v x) U ((valuation (M.take t)).v q) <
      (valuation (M.take b)).v q := by
  obtain ⟨dq,qt,path,par,bot,_⟩ := ex.span
  have ch := ex.child
  rw [children_take,List.mem_filter] at ch
  have pt : ExitPoint M x d q := ⟨ch.1,path,par,bot⟩
  have no : q+1 ∉ children M x := fun e =>
    not_anc_sib ch.1 e (by omega) (anc_between active _ (by omega) (by omega))
  have hi : U < (valuation (M.take b)).v q := by
    by_contra! lo
    exact no (pt.exit hs hv zero br (by omega) size (lo.trans_lt above)).1
  by_contra! big
  have bad : MovingExit M x b t d q U := ⟨ex,hi,move,big⟩
  exact no (bad.step hs hv zero br len size ot lt ab).2.1

theorem CountedSpan.short_bounds (hs : standard M) (hv : Prior M)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (bound : BranchBounds M x b a u m) (copies : OuterCopies M x b a u)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (active : Anc0 M (x+m) (x+t)) (pos : 1 < t) (before : l < t) (le : t ≤ u) :
    BranchBounds M x b a t m := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := active.le
  have old := (mem_children f.left).1
  have len : x+t < b := by omega
  have lt : x+t < (M.take b).length := by rw [List.length_take];omega
  have take : (M.take b).take (x+t) = M.take (x+t) := by rw [List.take_take,min_eq_left len.le]
  have good := (hv _ (by omega : x+t < M.length)).1.1
  have st := Sibling.take (i:=x+t) hs
  have z' : entry (M.take (x+t)) 2 x = 0 := by rw [entry_take M 2 (by omega),copies.zero]
  have ml : x+m < x+t := by
    obtain ⟨A,eq,_⟩ := cnt.tail.old
    have := (mem_children (cl_mem_children (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [eq]))).1
    omega
  have child : x+m ∈ children (M.take (x+t)) x := by
    rw [children_take,List.mem_filter];exact ⟨f.left,decide_eq_true ml⟩
  have root := copies.root _ pos le
  have fix := cnt.inner_fixed hs hv bound before le
  have map := copies.maps _ pos le
  have oa := copies.ot
  have branch : HighBranch (M.take (x+t)) (x) (x+t-1) := by
    apply HighBranch.take _ (by omega)
    exact ⟨anc_between f.source.path _ (by omega) (by omega),fun _ hc l => f.source.high _ hc (by omega)⟩
  intro e path old nb
  have xe := (mem_children f.left).1.trans_le path.le
  have el : e < (M.take (x+t)).length := by rw [List.length_take];omega
  have lo := prior_le hs hv old len.le f.size
  have lv := prior_v_le hs hv old len.le f.size
  by_cases gd : TRIO.le1 (M.take (x+t)) (x) e
  case neg =>
    obtain ⟨o,w⟩ := map.low _ xe el gd
    rw [o,w]
    exact ⟨interposed le_rfl lo (.inl rfl),interposed le_rfl lv (.inl rfl)⟩
  obtain ⟨o,w'⟩ := map.high _ xe el gd
  have high := guard_high st good gd xe
  have ov := good.ot_v _ ((mem_children child).1.trans (mem_children child).2)
  rw [root] at high ov
  rw [o,w']
  have pair := control_local (Sibling.take hs) (prior_part hv _) (hv _ f.size).1.1 lt
    (by rw [take];exact branch : HighBranch _ (x) (x+t-1))
    (by rw [take,List.length_take];omega) (by rw [take];exact z')
    (by rw [take];exact child : x+m ∈ children _ _) oa (by rw [take,root];exact f.lt)
    (by rw [take,root];exact fix) (by
      rw [take,root]
      intro z ex move
      exact inner_exit_bound hs hv copies.zero f.source len f.size oa f.lt ab cnt.stable.above active ex move)
    (by rw [take];exact anc0_to_take path old : Anc0 _ _ e) (by rwa [take]) (by rwa [take])
  unfold ShiftGrows IndexGrows at pair
  rw [take,root] at pair
  exact ⟨interposed (le_sh ov oa f.lt.le (good.ot_o _ el)) lo pair.1,
    interposed (le_shf_self ov oa f.lt.le (good.ot_v _ el) high.le) lv (pair.2 high)⟩





structure StrictWindow (M : Mat) (x b y t : Nat) : Prop extends InnerWindow M x b y t where
  gap : LayerGap M x y t
  strict : ∀ q, 1 < q → q ≤ t → BranchBounds M x b y q 0

theorem ActivePath.ZeroNode.strict_window (hs : standard M) (hv : Prior M)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (bound : BranchBounds M x b a u m) (copies : OuterCopies M x b a u)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (start : InnerStart M (x+z') b (a+z') (u-z')) :
    StrictWindow M (x+z') b (a+z') (u-z') := by
  have f := cnt.frame
  have := cnt.before_node cur
  refine ⟨cur.window hs hv cnt bound copies start,(f.gap.layer f.before.le).slice cur.old,?_⟩
  intro q pos len
  have active := cur.path.trans (anc_between cur.active (x+(z'+q)) (by omega) (by omega))
  have small := cnt.short_bounds hs hv bound copies ab active (by omega) (by omega) (by omega)
  intro e path lt nb
  rw [Nat.add_zero] at path
  rw [Nat.add_assoc] at lt nb
  rw [Nat.add_assoc x,Nat.add_assoc a,show a+z'-(x+z')=a-x by omega]
  exact small _ (cur.path.trans path) lt nb

theorem StrictWindow.equal (f : StrictWindow M x b y t)
    (pos : 1 < u) (le : u ≤ t) (q : Nat) (mem : q ∈ CL (M.take (x+u)) x)
    (eq : (valuation (M.take b)).o q = (valuation (M.take (y+u))).o (q+(y-x))) :
    (valuation (M.take (x+u))).o q = (valuation (M.take (y+u))).o (q+(y-x)) := by
  have p := (f.strict _ pos le).child (i:=x) (by rw [Nat.add_zero];exact .refl _) mem
  exact Eq.symm (of_not_not fun ne => (p.1.strict ne).ne eq.symm)

#print axioms ActivePath.ZeroNode.strict_window
#print axioms StrictWindow.equal
#print axioms CountedSpan.short_bounds
#print axioms inner_exit_bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
