import Inverse.VaultReturnTailGood

/-! # The terminal copy induces an evaluation on the original nested branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {V U : T}

theorem BranchStep.explicit (f : BranchStep M i j t V U) :
    i ≤ j ∧ BranchMap (M.take (i+t)) (M.take (j+t)) i (j-i) V U := by
  obtain ⟨_,d,rfl,map⟩ := f
  rw [Nat.add_sub_cancel_left]
  exact ⟨by omega,map⟩

theorem StrictWindow.structural (f : StrictWindow M x b y t)
    (pos : 1 < u) (len : u ≤ t) (g : BranchStep M y a u V U) :
    Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U := by
  have := f.before
  have left := (f.rows u pos len).structural (V:=V) (U:=V) (f.layer.prefix len)
  obtain ⟨le,right⟩ := g.explicit
  have res := left.next (j:=a-y) (W:=U) (R:=M.take (a+u)) (by
    rw [show x+(y-x)=y by omega]
    exact ⟨right.size,right.kids,right.cl,right.bump,right.jump,right.pos,right.bot⟩)
  rwa [show y-x+(a-y)=a-x by omega] at res

theorem high_tree (br : HighBranch M i (i+u-1)) (j) (ij : i ≤ j)
    (jl : j < (M.take (i+u)).length) : Anc0 (M.take (i+u)) i j := by
  rw [List.length_take] at jl
  exact anc0_to_take (anc_between br.path j ij (by omega)) (by omega)

theorem InnerEnd.link_step (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (start : InnerStart M x b y t) (le : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P) :
    BranchStep M i a u ((valuation M).v i) ((valuation M).v a) :=
  last.toCrossing.root_map hs hv h (last.path.rank.trans_lt hr) v.link v.size v.long
    (v.maps hs hv h hr start le last v.long le_rfl).1.1

theorem InnerEnd.tail (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (start : InnerStart M x b y t) (le : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P) :
    TailGood (M.take (a+u)) a := by
  have := v.size
  have := last.heart.before
  have := v.long
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt hr))
  have high := strict_guard h last.heart.guard last.heart.before.ne' sa
  have eq := (v.maps hs hv h hr start le last v.long le_rfl).1.1
  obtain ⟨root,d,hd,link⟩ := v.link_step hs hv h hr start le last
  have res := link.tail (Sibling.take hs) (hv _ (by omega : i+u < M.length)).1.1
    (by rw [entry_take M 2 (by omega),last.heart.zero]) (high_tree v.source) eq
    (by rw [← hd,root]) (h.sub _ last.size sa) high
  rwa [← hd] at res

theorem InnerEnd.revalue (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (start : StrictWindow M x b y t) (le : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P) :
    Revalue (M.take (x+u)) x (offsetVal (valuation (M.take (a+u))) (a-x)) := by
  have layer := (start.layer.prefix le).join (v.finish.layer v.before.le v.size)
  have map := (v.maps hs hv h hr start.toInnerStart le last v.long le_rfl).2
  have := v.long
  exact layer.revalue_tail hs (v.tail hs hv h hr start.toInnerStart le last)
    (by rw [entry_take M 2 (by omega),last.heart.bottom]) (high_tree v.target)
    (start.structural v.long le map)


#print axioms InnerEnd.revalue
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
