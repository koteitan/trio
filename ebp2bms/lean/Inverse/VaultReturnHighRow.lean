import Inverse.VaultReturnShield

/-! # All counted terms through the active child have large principal increments -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem tall_counted (hs : standard M) (hg : Good3 M (valuation M))
    (hc : k ∈ CL M i) (rise : entry M 1 i < entry M 1 k) (hz : entry M 2 k ≠ 0) :
    Tall ((valuation M).v i) ((valuation M).o k) := by
  have cons := consistent hs.1 hs.2
  have ch := cl_mem_children hc
  obtain ⟨ik,hk⟩ := mem_children ch
  have hi := ik.trans hk
  have par := par1_of_child (mem_children_iff.mp ch).2 rise
  have hp : Pieces (blocks M (valuation M) k) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o cons hg (mem_children hm).2)
  have he := subscript cons hk (by omega) hz par (hg.ot_v _ hi) hp
  have ready : Ready M (valuation M) (Classical.choose (rk_std hs.1 hs.2)) i :=
    ⟨cons,Classical.choose_spec (rk_std hs.1 hs.2),hi,
      fun _ hl _ => hg.ot_v _ hl,fun _ hl _ => hg.ot_o _ hl⟩
  have mn := ready.minimum hc (by omega) hz
  rw [par,he] at mn
  rw [o_cl_eq cons hg hk]
  refine ⟨_,he,?_⟩
  exact le_of_not_gt fun lt => mn.not_gt (add_lt_add_left _ lt)

theorem RaisedAt.all_tall (g : Chain M d j t) (hv : Prior M)
    (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1) :
    ∀ e ∈ kids (M.take (d+t+1)) (d+s), Tall ((valuation (M.take (d+t+1))).v (d+s)) e := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  have child := cl_mem_children hk
  have hl := (mem_children child).2
  rw [List.length_take] at hl
  rw [children_take,List.mem_filter] at child
  have hkc : k ≤ c := by
    by_contra! lt
    exact not_anc_sib rise.child child.1 lt.ne (anc_between rise.path k lt.le (by omega))
  obtain ⟨mid,hz'⟩ := rise.before_high g.std hz hk hkc
  have := g.before
  have := g.size
  have := rise.late
  apply tall_counted (Sibling.take g.std) (hv _ (by omega : d+t+1 < M.length)).1.1 hk
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    omega
  rw [entry_take M 2 (by omega),hz']
  decide

theorem OutputFailure.outrun_old (H : Data M p) (hv : Prior M)
    (ctx : Stage M p n rk d j t s true) {A : List Nat}
    (he : CL (M.take (d+t)) (d+s) = A ++ [c])
    (gt : (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c) :
    Outrun (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  obtain ⟨L,R,left,right,common,_⟩ := Chain.align_kids H.std hv ctx.window ctx.within he
  exact .inr ⟨A.map (valuation (M.take (d+t+1))).o,L.map (valuation (M.take (d+t+1))).o,R.map (valuation M).o,_,_,by rw [Divergence.kids,left,List.map_append,List.map_cons],
    by rw [Divergence.kids,right,List.map_append,List.map_cons,common],gt⟩


#print axioms RaisedAt.all_tall
#print axioms OutputFailure.outrun_old
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
