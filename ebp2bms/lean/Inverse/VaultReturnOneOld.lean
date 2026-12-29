import Inverse.VaultReturnOneRewrite

/-! # The case of a counted child in the old prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem OutputFailure.old_counted (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hcl : c ∈ CL (M.take (d+t)) (d+s)) :
    ∃ k, shk d (j-d) c ≤ k ∧ RaisedRewrite M d j t s c k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have path := rise.path
  obtain ⟨A,he⟩ := last_on_path hcl path
  obtain ⟨L,R,left,right,common,_⟩ := Chain.align_kids H.std hv g ctx.within he
  have hcl' : c ∈ CL (M.take (d+t+1)) (d+s) := by simp [left]
  have hp : Anc0 (M.take (d+t+1)) c (d+t) :=
    (anc0_congr_le (B:=d+t) (fun _ h => par_take M 0 _ (by omega : _ < d+t+1)) le_rfl).mpr path
  have hem : L = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    have hma : a ∈ CL (M.take (d+t+1)) (d+s) := by simp [left,ha]
    have hs := cl_sorted (M.take (d+t+1)) (d+s)
    rw [left] at hs
    have hca := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ ha
    have := (mem_children (cl_mem_children hma)).2
    rw [List.length_take] at this
    exact not_anc_sib (cl_mem_children hcl') (cl_mem_children hma) hca.ne
      (anc_between hp _ hca.le (by omega))
  subst L
  obtain ⟨gt,grow⟩ := ctx.strict_slot H hv h hh sharp he path
  have mem (k) (hk : k ∈ shk d (j-d) c::R) : k ∈ CL M (j+s) := by
    rw [right]
    exact List.mem_append_right _ hk
  have lt (k) (hk : k ∈ shk d (j-d) c::R) :
      (valuation M).o k < (valuation (M.take (d+t+1))).o c := by
    rcases List.mem_cons.mp hk with rfl|hk
    · exact gt
    have dec := hh _ (by omega : j+s < M.length) ctx.small
    change ((CL M (j+s)).map (valuation M).o).Pairwise _ at dec
    rw [right,List.map_append,List.map_cons] at dec
    exact ((List.pairwise_cons.mp (List.pairwise_append.mp dec).2.1).1 _
      (List.mem_map_of_mem hk)).trans_lt gt
  apply bad.last_rewrite H hv h hh ctx sharp rise.bottom grow hcl'
    (P:=A.map (valuation (M.take (d+t+1))).o)
    (R:=(shk d (j-d) c :: R).map (valuation M).o)
    (by rw [Divergence.kids,left,List.map_append,List.map_singleton])
    (by rw [Divergence.kids,right,List.map_append,common])
  · intro e hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    exact lt k hk
  intro e hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
  refine ⟨k,mem k hk,?_,rfl⟩
  rcases List.mem_cons.mp hk with rfl|hk
  · exact le_rfl
  have order := cl_sorted M (j+s)
  rw [right] at order
  exact ((List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ hk).le

theorem RaisedRewrite.not_thin (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) (hc : c ∈ CL (M.take (d+t+1)) (d+s))
    (w : RaisedRewrite M d j t s c k) : ¬ Thin M k := by
  intro thin
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have cons := consistent ht.1 ht.2
  have hg := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm := cl_mem_children hc
  have ha' := (mem_children hm).2
  have hp := (mem_children_iff.mp hm).2
  have hin := ha'
  rw [List.length_take] at hin
  have he : entry (M.take (d+t+1)) 1 (d+s) < entry (M.take (d+t+1)) 1 c := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    have := rise.rise
    omega
  have hpar := par1_of_child hp he
  have ready : Ready (M.take (d+t+1)) (valuation (M.take (d+t+1)))
      (Classical.choose (rk_std ht.1 ht.2)) (d+s) :=
    ⟨cons,Classical.choose_spec (rk_std ht.1 ht.2),hl,
      fun a ha _ => hg.ot_v a ha,fun a ha _ => hg.ot_o a ha⟩
  have hgt := ready.minimum hc (by omega) (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide)
  rw [hpar] at hgt
  have child := cl_mem_children w.child
  have hk' := (mem_children child).2
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp w.child).2
  have rank := (h.rank _ hr).2.1 _ child cnt.1 cnt.2
  have hlim : add ((valuation M).v k) (omega one) ≤ (valuation (M.take (d+t+1))).v c := by
    have := w.raised
    rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) thin.1 (by omega),add_assoc',
      show add one (omega one) = omega one by decide,bad.equal]
    exact hgt
  have bound := thin.argument H h hh (hg.ot_v _ ha') hk' (rank.trans ctx.small)
    (fun nn r => ctx.prior nn (r.trans rank)) hlim
  exact bound.not_ge ((counted_floor cons hg hc).trans w.reaches)

#print axioms OutputFailure.old_counted
#print axioms RaisedRewrite.not_thin
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
