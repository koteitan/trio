import Inverse.VaultReturnCopyMap

/-! # Both subscripts of a nonempty matched child list are fixed in the full matrix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem high_read (hs : standard M) (hv : Prior M) (hl : i+t ≤ M.length) (ht : 1 < t)
    (child : i+1 ∈ children M i) (mid : entry M 1 i < entry M 1 (i+1)) :
    (valuation (M.take (i+t))).v i = (valuation M).v i := by
  apply read_prefix hs hv (by omega : i+1 < i+t) (by omega) hl
  rw [par_take M 1 _ (by omega)]
  exact .inl (par1_of_child (mem_children_iff.mp child).2 mid)

namespace Heart
variable (f : Heart M i (i+d) r)
include f

theorem left_rise (hs : standard M) (match' : HeartMatch M i (i+d) r t)
    (hc : c ∈ children M i) (hl : c ≤ i+t) :
    entry M 1 i < entry M 1 c := by
  have := f.before
  obtain ⟨b,hb,path⟩ := child_toward f.path f.before.ne f.guard.2.1
  have e := (le1_window f.guard.2.1 f.path).mp f.guard _ (anc0_of_child hb) path
    (mem_children hb).1.ne'
  apply e.trans_le
  apply child_mid hs hc hb
  by_contra! lt
  by_cases le : c ≤ i+d
  · exact not_anc_sib hb hc lt.ne (anc_between path _ lt.le le)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i+d ≤ c)
  have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp hc).2
  have := f.deep_left f.before match' (i+u) (by omega) (by omega)
  have := match'.depth (by omega : u < t)
  have := anc0_e0_lt f.path f.before.ne
  omega

theorem guarded_children (hs : standard M) (match' : HeartMatch M i (i+d) r t)
    (hl : i+d+t ≤ M.length) :
    ∀ c ∈ children (M.take (i+t)) i, Counted (M.take (i+t)) i c →
      TRIO.le1 (M.take (i+t)) i c := by
  intro c hc _
  rw [children_take,List.mem_filter] at hc
  have lt : c < i+t := of_decide_eq_true hc.2
  rw [take_guard (by omega) lt]
  exact le1_par1_up (le1_self f.guard.1)
    (par1_of_child (mem_children_iff.mp hc.1).2 (f.left_rise hs match' hc.1 lt.le))
    (mem_children hc.1).2

theorem fixed_roots (hs : standard M) (hv : Prior M) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) (ht : 1 < t) :
    (valuation (M.take (i+t))).v i = (valuation M).v i ∧
    (valuation (M.take (i+d+t))).v (i+d) = (valuation M).v (i+d) := by
  have := f.before
  obtain ⟨b,hb,_⟩ := child_toward f.path f.before.ne f.guard.2.1
  have lc := first_child hb
  have lm := f.left_rise hs match' lc (by omega)
  refine ⟨high_read hs hv (by omega) ht lc lm,high_read hs hv hl ht ?_ ?_⟩
  · have lmem : i+1 ∈ children (M.take (i+t)) i := by
      rw [children_take,List.mem_filter];exact ⟨lc,decide_eq_true (by omega)⟩
    have frame := f.frame hs pos match' hl (by omega)
    have hm : i+d+1 ∈ children (M.take (i+d+t)) (i+d) := by
      rw [frame.kids i le_rfl frame.valid,show i+d+1 = i+1+d by omega]
      exact List.mem_map_of_mem lmem
    rw [children_take,List.mem_filter] at hm
    exact hm.1
  have g := le1_par1_up (le1_self f.guard.1)
    (par1_of_child (mem_children_iff.mp lc).2 lm) (mem_children lc).2
  rw [match'.middle (u:=1) ht,if_pos g,← f.mid]
  omega

end Heart


#print axioms Heart.guarded_children
#print axioms Heart.fixed_roots
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
