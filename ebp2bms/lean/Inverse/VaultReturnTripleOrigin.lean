import Inverse.VaultReturnVisitTriple

/-! # A drop at a high triple leaf has a strict guard bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L P : List T} {w : T}

theorem Chase.triple_bound (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (all : Chase M rk (j+s) (kids (M.take (d+t+1)) (d+s)) a L)
    (fit : Fit M (d+s) a r (m+2)) (al : a+(m+2) < M.length)
    (ch : d+s+m ∈ children M (d+s)) (tr : Triple M (d+s+m))
    (dep : entry M 0 (a+(m+2)) = entry M 0 a + 3)
    (high : entry M 1 (d+s) < entry M 1 (a+(m+2))) :
    ∃ k, TRIO.le1 M k a ∧ entry M 1 (a+m+2) ≤ entry M 1 k ∧
      (valuation M).v k < (valuation (M.take (d+t+1))).v (d+s+m+2) := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have hl : d+t+1 < M.length := by omega
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have br := rise.branch H.std hz
  have left : entry M 0 (d+s+(m+2)) = entry M 0 (d+s)+3 := by
    rw [← Nat.add_assoc,X.r0p _ _ (mem_children_iff.mp tr.grand).2,
      X.r0p _ _ (mem_children_iff.mp tr.bumpChild).2,X.r0p _ _ (mem_children_iff.mp ch).2]
  obtain ⟨_,_,fit',len⟩ := all.replay H.std hv h g rise ctx.small
  have := fit'.toFit.maximal fit.same al.le
  have mid : entry M 1 (d+s+(m+2)) = entry M 1 (d+s)+1 := by
    rw [← Nat.add_assoc,tr.mid,(br.high _ ch (by omega)).1]
  obtain ⟨i,k,a',q,D,P',w',r',u,path,step,tail,replay,l,bound⟩ :=
    all.origin_at_depth H.std hv h g rise ctx.small left mid (tr.leaf H.std).1 fit al dep high
  obtain ⟨_,_,actual,short⟩ := path.replay H.std hv h g rise ctx.small
  have := actual.toFit.maximal replay.same replay.size
  have sm := path.rank.trans_lt ctx.small
  have sm' := step.smaller.trans sm
  have prev : Before M p rk (rk true i) := fun nn hr => ctx.prior nn (hr.trans_le path.rank)
  have va := h.sub _ step.size ((h.rank _ step.size).1.trans sm')
  obtain ⟨R,total⟩ := (path.move step).sublist
  obtain ⟨_,le,abs⟩ := (path.move step).absorbs H h hh ctx.prior ctx.small rise.bottom
  have fix : P'.map (sh ((valuation M).v (j+s)) ((valuation M).v a')) = P' := by
    rcases le.lt_or_eq with lt|e
    · exact rise.fixed_prefix H hv ht g hz eq va lt abs total (step.tall w' (by simp)).2.above
    rw [e]
    refine Eq.trans ?_ (List.map_id _)
    exact List.map_congr_left (fun _ he => same_sh va (step.sorted.1 _ (List.mem_append_left _ he)).1)
  have ge := replay.ge
  rw [eq] at fix ge abs
  have res := step.triple_prefix H hv ht h hh prev sm replay.toFit br
    ((g.same s ctx.within).2.2.trans rise.bottom) (by omega) hl total fix ge abs ch tr l
  obtain ⟨b,hb,eb,ev⟩ := tail.guard_from (le1_self step.size)
  exact ⟨b,hb,bound.trans_eq eb.symm,ev.trans_lt res.2.2.above⟩


#print axioms Chase.triple_bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
