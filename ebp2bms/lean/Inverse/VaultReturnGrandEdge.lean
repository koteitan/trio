import Inverse.VaultReturnHighGrand

/-! # The first difference after a high leaf stays inside its parent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem HighGrand.par (g : HighGrand M x m l) : Ytosk.par M 1 (x+l) = some x :=
  par1_same_of_eq (mem_children g.leaf).2 (mem_children_iff.mp g.leaf).2 g.same
    (par1_of_child (mem_children_iff.mp g.child).2 (by have := g.mid;omega))

theorem HighGrand.next (g : HighGrand M x m l)
    (path : Anc0 M x (x+l+1)) (hl : x+l+1 < M.length) :
    Anc0 M (x+m) (x+l+1) ∨ x+l+1 ∈ children M x := by
  have := (mem_children g.child).1
  have := (mem_children g.leaf).1
  obtain ⟨j,hj,sub⟩ := child_toward path (by omega) hl
  rcases sub.le.eq_or_lt with rfl|lt
  · exact .inr hj
  have e := anc_between sub (x+l) (by omega) (by omega)
  have same : j = x+m := by
    by_contra ne
    rcases anc0_total e (anc0_of_child g.leaf) with h|h
    · exact not_anc_sib hj g.child ne h
    exact not_anc_sib g.child hj (Ne.symm ne) h
  exact .inl (same ▸ sub)

theorem HighGrand.end_plain (hs : standard M) (g : Fit M x a r (l+1))
    (gap : HeartGap M x a r (l+1)) (left : x+l+1 ∈ children M x)
    (zero : entry M 2 a = 0) (f : HighGrand M a m l) :
    upg M (a+l) = none := by
  cases e : upg M (a+l) with
  | none => rfl
  | some j =>
    obtain ⟨i,hp,hq,col',cases⟩ := upg_spec e
    rw [f.par] at hp
    obtain rfl := Option.some.inj hp
    rcases cases with rfl|⟨ha,hb⟩
    · have := gap.size
      have child : a+(l+1) ∈ children M a := mem_children_iff.mpr
        ⟨gap.size,par0_of_upgshape hq (e0_of_col col')⟩
      exact ((g.direct_drop hs gap left (anc0_of_child child)).2
        ⟨par1_entry_lt hq,(e2_of_col col').trans (by rw [zero])⟩).elim
    have less := upg_climb_e0 e (by omega)
    rw [show a+l+1 = a+l+1 by omega] at less
    have := e0_of_col col'
    have := g.depth
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have drop := gap.drop
    rw [entry_col M (a+(l+1))] at drop
    simp only [heartCol,TRIO.collt,← Nat.add_assoc] at drop
    omega


theorem children_nil_next (out : ¬ Anc0 M i (i+1)) : CL M i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have ch := cl_mem_children hc
  exact out (anc_between (anc0_of_child ch) (i+1) (by omega) (mem_children ch).1)

theorem CountedSpan.next_path (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (fit : Fit M x a r u) (zero : entry M 2 a = 0)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (high : entry M 1 (x+l) = entry M 1 x+1)
    (eq : u = l+1) : Anc0 M (x+m) (x+l+1) := by
  subst u
  have f := cnt.frame
  obtain ⟨lc,rc,_,mem⟩ := cnt.tail.grands H.std f high
  have := f.len
  have := f.size
  have := f.gap.size
  have := (mem_children lc.child).1
  have := (mem_children lc.leaf).1
  rcases lc.next (anc_between f.source.path _ (by omega) (by omega)) (by omega) with path|child
  · exact path
  have off : ¬ Anc0 M (x+m) (x+(l+1)) :=
    not_anc_sib lc.child child (by omega)
  have right : ¬ Anc0 M (a+l) (a+l+1) :=
    fun h => off (high_ancestor f.gap f.inside ((anc0_of_child rc.leaf).trans h))
  have gain := cnt.change.resolve_left (fun h => off ((anc0_of_child lc.leaf).trans h))
  have no := rc.end_plain H.std fit f.gap child zero
  have eq := plain H.std hv f.gap.size.le (by omega : a+l < a+(l+1)) rc.zero no
  have st := Sibling.take (i:=a+(l+1)) H.std
  have hl : a+l < (M.take (a+(l+1))).length := by rw [List.length_take];omega
  have em : CL (M.take (a+(l+1))) (a+l) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children he)
    rw [List.length_take] at le;omega
  have sm := (rank_at_child h mem).trans ((rank_at_child h f.right).trans hr)
  rw [(output h hh (by omega) sm).1,o_cl_eq (consistent st.1 st.2) (hv _ f.gap.size).1.1 hl,
    eq,em,children_nil_next right] at gain
  exact (lt_irrefl _ gain).elim


#print axioms CountedSpan.next_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
