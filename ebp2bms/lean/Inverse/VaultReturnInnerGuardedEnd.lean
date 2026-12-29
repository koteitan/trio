import Inverse.VaultReturnLayerLeaf

/-! # A guard for every low leaf exposed at the outer cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


def GuardedEnd (M : Mat) (x b y t : Nat) : Prop :=
  ∀ m, Opened M x (x+m) (x+t) →
    entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y →
    ∃ k, TRIO.le1 M k y ∧ entry M 1 (y+t) ≤ entry M 1 k ∧
      (valuation M).v k < (valuation (M.take b)).v (x+t)

theorem ActivePath.ZeroNode.end_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l z') :
    GuardedEnd M (d+s+z') (d+t+1) (a+z') (u-z') := by
  have := cur.old
  have := cnt.frame.size
  have := cnt.frame.len
  intro e op dep
  rw [show d+s+z'+(u-z')=d+s+u by omega] at op dep ⊢
  rw [show a+z'+(u-z')=a+u by omega] at dep ⊢
  rw [Nat.add_assoc (d+s)] at op
  have := op.old
  obtain ⟨leaf,bot,_⟩ := op.leaf H.std (by omega)
  have depth := gap.same.depth cur.old
  have := v.finish.depth
  have inner := (gap.layer v.finish.before.le).carry (by omega) (by omega : z'+e < u)
    (anc0_of_child leaf)
  have peer := direct_peer H.std gap (by omega : z'+e < u) leaf inner
  obtain ⟨b,gd,_,high,lt⟩ := ActivePath.CountedSpan.grand_guard H hv ht h hh ctx rise eq last v
    gap slot cnt cur.bridge cur.path op.child (by omega) op.bot leaf bot peer
  exact ⟨b,gd,high,lt⟩

theorem GuardedEnd.low (hs : standard M)
    (start : StrictWindow M x b y t) (end' : GuardedEnd M x b y t)
    (fit : Fit M y a r s) (cut : u = min t s)
    (f : Opened M x (x+m) (x+u)) (room : a+u < M.length)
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
  obtain ⟨_,zero,mid⟩ := f.leaf hs (by omega)
  have := f.high
  have drop := start.gap.drop same 0 (by omega) start.active
  simp only [Nat.add_zero] at drop
  have ng : ¬ TRIO.le1 M y (y+t) := by
    intro g
    have := (le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) (by omega)
    omega
  rwa [if_neg ng,Nat.add_zero] at le



theorem InnerWindow.open_copy (start : InnerWindow M x b y t)
    (pos : 1 < u) (lt : u < t) (f : Opened M x (x+m) (x+u)) :
    Opened M y (y+m) (y+u) := by
  have := start.before
  have := start.rightLen
  have := f.old
  have := f.high
  have := (mem_children f.child).1
  have e := (start.rows _ pos lt.le).keys x le_rfl (by omega)
  have next := (start.rows (u+1) (by omega) (by omega)).keys x le_rfl (by omega)
  have k := (start.rows _ pos lt.le).tree x le_rfl (by omega)
  rw [show x+(y-x)=y by omega] at e k next
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  have old : x+m ∈ children (M.take (x+u)) x := by
    rw [children_take,List.mem_filter];exact ⟨f.child,decide_eq_true (by omega)⟩
  have mem := List.mem_map_of_mem (f:=(· + (y-x))) old
  dsimp only at mem
  rw [← k,show x+m+(y-x)=y+m by omega,children_take,List.mem_filter] at mem
  have g := le1_par1_up (le1_self (by omega))
    (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) (mem_children f.child).2
  have md := start.layer.along 0 m (by omega) g
  simp only [Nat.add_zero] at md
  refine ⟨mem.1,by omega,by omega,(start.layer.bot m (by omega)).trans f.bot,?_,?_⟩
  · rw [e]
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    obtain rfl : j = x+m := by omega
    exact f.hidden hj
  rw [next]
  exact List.mem_map.mpr ⟨_,f.counted,by omega⟩

theorem InnerWindow.leaf_le (hs : standard M) (start : InnerWindow M x b y t)
    (lt : u < t) (f : Opened M x (x+m) (x+u)) :
    (valuation (M.take (y+t))).v (y+u) ≤ (valuation (M.take b)).v (x+u) := by
  have := start.before
  have := start.len
  have := start.size
  have := start.long
  obtain ⟨_,bot,_⟩ := f.leaf hs (by omega)
  have nb : TNB M (x+u) := by
    intro j _ he
    have := e2_of_col he
    change entry M 2 (x+u) = 1 at this
    omega
  have bound := (start.bound _ start.long le_rfl (x+u) (by omega) (by omega) nb).2.2.2
  rwa [show x+u+(y-x)=y+u by omega] at bound

#print axioms InnerWindow.open_copy
#print axioms InnerWindow.leaf_le
#print axioms ActivePath.ZeroNode.end_guard
#print axioms GuardedEnd.low
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
