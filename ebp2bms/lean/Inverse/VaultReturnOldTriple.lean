import Inverse.VaultReturnOldStable

/-! # A change propagated through a triple reaches another matched sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Triple.end_plain (hs : standard M) (g : Fit M x a r (m+3))
    (gap : HeartGap M x a r (m+3)) (left : x+m+3 ∈ children M x)
    (ch : a+m ∈ children M a) (hi : entry M 1 a < entry M 1 (a+m))
    (zero : entry M 2 a = 0) (f : Triple M (a+m)) :
    upg M (a+m+2) = none := by
  cases e : upg M (a+m+2) with
  | none => rfl
  | some j =>
    obtain ⟨i,hp,hq,col',cases⟩ := upg_spec e
    rw [f.parent ch hi] at hp
    obtain rfl := Option.some.inj hp
    rcases cases with rfl|⟨ha,hb⟩
    · have := gap.size
      have child : a+(m+3) ∈ children M a := mem_children_iff.mpr
        ⟨gap.size,par0_of_upgshape hq (e0_of_col col')⟩
      exact ((g.direct_drop hs gap left (anc0_of_child child)).2
        ⟨par1_entry_lt hq,(e2_of_col col').trans (by rw [zero])⟩).elim
    have less := upg_climb_e0 e (by omega)
    rw [show a+m+2+1 = a+m+3 by omega] at less
    have := e0_of_col col'
    have := g.depth
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have drop := gap.drop
    rw [entry_col M (a+(m+3))] at drop
    simp only [heartCol,TRIO.collt,← Nat.add_assoc] at drop
    omega

theorem Triple.further (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (small : rk false (a+m) < rk true a)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u)
    (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (len : x+u < b) (bl : b < M.length) (l : m+2 < u)
    (cl : x+m ∈ children M x) (ch : a+m ∈ children M a)
    (hi : entry M 1 a < entry M 1 (a+m)) (top : entry M 2 (a+m) = 1)
    (bot : entry M 2 a = 0) (f : Triple M (a+m))
    (ne : (valuation (M.take (a+u))).v (a+m) ≠ (valuation M).v (a+m)) : m+3 < u := by
  by_contra! bound
  obtain rfl : u = m+3 := by omega
  have al := gap.size
  have other := gap.same.triple hs (by omega) l ch hi f
  have next := (other.guide hs cl br zero (by omega) (by omega)).1
  have plain' := f.end_plain hs fit gap next ch hi bot
  have eq := plain hs hv al.le (by omega : a+m+2 < a+(m+3)) (f.leaf hs).1 plain'
  have st := Sibling.take (i:=a+(m+3)) hs
  have old := f.take (by omega : a+m+2 < a+(m+3))
  have root := read_prefix hs hv (by omega : a+m < a+(m+3)) (mem_children ch).1 al.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 hi))
  have repr := (old.value st (hv _ al).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      a+m ∈ children _ a)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact hi)
    (by rw [entry_take M 2 (by omega),top])).2
  apply ne
  rw [repr,root,(f.ranked hs h hh ch hi top hr small).2.2,eq]


#print axioms Triple.end_plain
#print axioms Triple.further
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
