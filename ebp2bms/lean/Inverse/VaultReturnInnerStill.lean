import Inverse.VaultReturnInnerCutCases

/-! # Isolation of an outer shift when the last column reads an inner parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


variable {N : Mat} {U : T}

theorem BranchMap.still_below (hs : standard M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (end' : x+1 = M.length) (hz : entry M 2 i = 0)
    (hd : d ∈ children M i) (endPath : Anc0 M d x)
    (avoid : par M 1 x ≠ some i ∨ entry M 2 x ≠ 0)
    (ot : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation M).v d) = (valuation M).v d)
    (f : BranchMap M N i a ((valuation M).v i) U)
    (path : Anc0 M d k) (hl : k < M.length) (nb : TNB M k) :
    (valuation N).o (k+a) = (valuation M).o k ∧
    (valuation N).v (k+a) = (valuation M).v k := by
  have ik := (mem_children hd).1.trans_le path.le
  by_cases g : TRIO.le1 M i k
  case neg => exact f.low k ik hl g
  obtain ⟨o,v⟩ := f.high k ik hl g
  rw [o,v]
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have node := local_guard hs hg hd path nb g
  suffices base : ∀ e, LocalNode M i d e → par M 1 e = some i →
      shf ((valuation M).v i) U ((valuation M).v e) = (valuation M).v e by
    have both := local_fix hs hg hr br.path end' hz hd ot lt base (rk true k) k node
    exact ⟨both.1 le_rfl,both.2 (hr k hl).1.le (guard_high hs hg g ik)⟩
  intro e n p
  by_contra ne
  have ex := n.exit_of_move hs hg br end' hz hd p fix ne
  rcases ex.out with last|⟨next,_⟩
  · obtain rfl : e = x := by omega
    exact avoid.elim (· p) (· ex.bot)
  have := n.inside.le
  have := (mem_children next).2
  exact not_anc_sib hd next (by omega) (anc_between endPath _ (by omega) (by omega))

theorem CountedSpan.before_node
    (cnt : CountedSpan M x b i k a r u m l D F)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z') :
    l ≤ z' := by
  obtain ⟨A,old,_⟩ := cnt.tail.old
  have ch := cl_mem_children (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old])
  rw [children_take,List.mem_filter] at ch
  have := of_decide_eq_true ch.2
  have := cur.path.le
  have top := (cnt.frame.source.high _ cnt.frame.left
    (by have := cnt.frame.inside;have := cnt.frame.len;omega)).2
  have := cur.left.here
  have ne : x+m ≠ x+z' := by intro e;rw [e] at top;omega
  by_contra! lt
  have edge := anc_between cur.active (x+l) (by omega) (by omega)
  have below := anc0_par edge (by omega) (mem_children_iff.mp ch.1).2
  have := below.le
  omega



theorem CountedSpan.inner_fixed (hs : standard M) (hv : Prior M)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (bound : BranchBounds M x b a u m)
    (before : l < t) (le : t ≤ u) :
    shf ((valuation (M.take b)).v x) ((valuation M).v a)
        ((valuation (M.take (x+t))).v (x+m)) = (valuation (M.take (x+t))).v (x+m) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := f.before
  have := f.inside
  have := (mem_children f.left).1
  obtain ⟨A,old,_⟩ := cnt.tail.old
  have ch := cl_mem_children (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old])
  have := (mem_children ch).1
  rw [children_take,List.mem_filter] at ch
  have cnt' : Counted (M.take (x+u)) (x+m) (x+l) :=
    of_decide_eq_true (List.mem_filter.mp (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [old])).2
  have freeze : ∀ q, l < q → q ≤ u →
      (valuation (M.take (x+q))).v (x+m) = (valuation M).v (x+m) := by
    intro q hq hi
    apply frozen hs hv (by omega) (by omega)
    intro top
    have hn := cnt'.1
    have he := bump_of_topped (Sibling.take (i:=x+q) hs)
      (show x+l ∈ children (M.take (x+q)) (x+m) by
        rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩) top
    rw [col_take M (by omega),bump_take M (by omega)] at hn he
    exact hn he
  rw [freeze t before le,← freeze u (by omega) le_rfl]
  have high := (f.source.high _ f.left (by omega)).1
  have guard := le1_par1_up (le1_self (by omega : x < M.length))
    (par1_of_child (mem_children_iff.mp f.left).2 (by omega)) (by omega : x+m < M.length)
  have e := (f.link.high _ (by omega) (by rw [List.length_take];omega)
    ((take_guard (by omega : x+u ≤ M.length) (by omega)).mpr guard)).2
  have pair := (bound _ (.refl _) (by omega) (by
    intro j hp
    rw [par_take M 0 _ (by omega),(mem_children_iff.mp f.left).2] at hp
    cases hp
    rw [col_take M (by omega),bump_take M (by omega)]
    exact fun hit => (by have := bump_e1 hit;omega))).2
  exact e.symm.trans ((pair.upper.trans_eq cnt.stable.short.symm).antisymm pair.le)

#print axioms CountedSpan.inner_fixed
#print axioms BranchMap.still_below
#print axioms CountedSpan.before_node
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
