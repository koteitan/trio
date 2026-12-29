import Inverse.VaultReturnOneDrop

/-! # The gap between the rewriting subscript and the last left subscript

Both have the same base. The larger one adds a principal term
of size at least omega, absorbing the smaller increment.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem RaisedRewrite.limit (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) (hc : c ∈ CL (M.take (d+t+1)) (d+s))
    (w : RaisedRewrite M d j t s c k) : add ((valuation M).v k) (omega one) ≤ (valuation (M.take (d+t+1))).v c := by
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
  have := w.raised
  by_cases bot : entry M 2 k = 0
  · rw [raised_one H h child ((h.rank _ hr).1.trans ctx.small) bot (by omega),add_assoc',
      show add one (omega one) = omega one by decide,bad.equal]
    exact hgt
  have hpar' := par1_of_child (mem_children_iff.mp child).2
    (by omega : entry M 1 (j+s) < entry M 1 k)
  have sub := (h.rank _ hk').1.trans (rank.trans ctx.small)
  have pr : Pieces (blocks M (valuation M) k) := by
    apply pieces_iff.mpr
    intro b hb eb v hv'
    have hvk := (((h.rank _ hk').2.2 (by omega)).2.2 bot b hb eb v hv').trans sub
    exact ⟨h.out _ (mem_children hv').2 hvk,o_psi_form h.cons (mem_children hv').2⟩
  have pl : Pieces (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) c) :=
    pieces_iff.mpr (fun _ _ _ _ hk => single_o cons hg (mem_children hk).2)
  have right := subscript h.cons hk' (by omega) bot hpar'
    (h.sub _ hr ((h.rank _ hr).1.trans ctx.small)) pr
  have left := subscript cons ha' (by omega)
    (by rw [entry_take M 2 (by omega : c < d+t+1),hz];decide) hpar (hg.ot_v _ hl) pl
  rw [bad.equal] at right
  have lt := w.lower
  rw [right,left] at lt ⊢
  have le : omega one ≤ weight (blocks (M.take (d+t+1)) (valuation (M.take (d+t+1))) c) := by
    change add ((valuation (M.take (d+t+1))).v (d+s)) (omega one) ≤ _ at hgt
    rw [left] at hgt
    exact le_of_not_gt fun h => hgt.not_gt (add_lt_add_left _ h)
  exact (add_le_add_left _ le).trans_eq (add_omega_absorb lt)

theorem last_step {a : Nat} (hs : standard M) (good : Good3 M (valuation M))
    (hc : c ∈ CL M x) (path : Anc0 M c a) (hl : a+1 = M.length) :
    ∃ e b, isOT (psi ((valuation M).v c) b z) = true ∧
      argAt M x = step ((valuation M).v x) e ((valuation M).v c) b z := by
  obtain ⟨A,B,he⟩ := List.append_of_mem hc
  have hm := cl_mem_children hc
  have hx := (mem_children hm).1.trans (mem_children hm).2
  have hem : B = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have hu' : u ∈ CL M x := by simp [he,hu]
    have hcu := (sib_order (cl_sorted _ _) he).2 u hu
    have := (mem_children (cl_mem_children hu')).2
    exact not_anc_sib hm (cl_mem_children hu') hcu.ne (anc_between path u hcu.le (by omega))
  subst B
  have hcl := (mem_children hm).2
  obtain ⟨b,hb⟩ := o_psi_sub (consistent hs.1 hs.2) hcl
  rw [sf_ot (good.ot_v _ hcl)] at hb
  have hot := good.ot_o _ hcl
  rw [hb] at hot
  have row : Row (kids M x) := cl_vals (consistent hs.1 hs.2) good hx
  change Row ((CL M x).map (valuation M).o) at row
  rw [he,List.map_append,List.map_singleton,hb] at row
  refine ⟨spArg ((valuation M).v x) z (sumN (A.map (valuation M).o)),b,hot,?_⟩
  rw [argAt,t2B,he,List.map_append,List.map_singleton,hb,
    (row_append (a:=(valuation M).v x) row).2,sumN_single hot]
  rfl

#print axioms RaisedRewrite.limit
#print axioms last_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
