import Inverse.VaultReturnSealed

/-! # Internal comparisons depend only on alignment and the final upgrade bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Lean in
set_option maxHeartbeats 3500000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let src := `Ytosk.Inverse.Extension.Walk.Ranked.Cut
    let dst := `Ytosk.Inverse.Extension.Walk.Ranked.Cut.Sealed
    let env ← getEnv
    let mut refs : NameMap Name := {}
    for n in [``ReturnGap, ``ReturnGap.before, ``ReturnGap.size, ``ReturnGap.pos, ``ReturnGap.same,
        ``Chain, ``Chain.toReturnGap, ``Chain.sync, ``Chain.kids, ``Chain.cl, ``Chain.raised,
        ``Chain.at_jump, ``Chain.forward_left, ``Chain.parents] do
      refs := refs.insert n (n.replacePrefix src dst)
    for n in [``Chain.zero, ``Chain.blocks_eq, ``Chain.inserted, ``Chain.weights, ``Chain.positive,
        ``Chain.sub, ``Chain.align_kids, ``Chain.from_children, ``Chain.out,
        ``Chain.cl_length, ``Chain.old_index] do
      let some (.thmInfo thm) := env.find? n | throwError "Missing theorem {n}"
      let name := n.replacePrefix src dst
      let rename := fun e => Expr.replace (fun
        | .const k us => (refs.find? k).map fun v => .const v us
        | _ => none) e
      Lean.addDecl <| .thmDecl { thm with name, type := rename thm.type, value := rename thm.value, all := [name] }
      refs := refs.insert n name

namespace Sealed
theorem need_path (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (g : Chain M d j t) (within : s < t) (small : rk true (j+s) < rk true n) (need : Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
      (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))) :
    Anc0 M (j+s) (j+t) := by
  have := g.before
  have := g.size
  have := within
  by_cases hne : CL M (j+s) = CL (M.take (j+t)) (j+s)
  case neg => exact growing_list H.std hv (by omega) g.size hne
  have len : (kids M (j+s)).length = (CL (M.take (j+t)) (j+s)).length := by
    rw [Divergence.kids,List.length_map,hne]
  cases need with
  | fresh P l r x sz hL hR =>
    rw [hR,List.length_append,List.length_cons] at len
    omega
  | rewrite P l r x w b a y sz hL hR _ hm hy hsub hlt =>
    rw [hR,List.length_append,List.length_cons] at len
    obtain rfl : r = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : psi a y z = x := List.mem_singleton.mp hm
    have hy' := (z_le _).trans_lt hy
    rw [g.cl_length within] at sz
    rcases nil_or_snoc (CL (M.take (d+t)) (d+s)) with he|⟨A,c,he⟩
    · simp [he] at sz
    have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
    obtain ⟨hxc,hcl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hcl
    obtain ⟨L,R,left,right,_⟩ := Chain.align_kids H.std hv g within he
    unfold Divergence.kids at hL hR
    rw [left] at hL
    rw [right] at hR
    simp only [he,List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at sz
    have eqL := (at_place hL sz).1
    have eqR := (at_place hR (by rw [List.length_map,sz])).1
    have hm : shk d (j-d) c ∈ CL M (j+s) := by simp [right]
    have cnt : Counted M (j+s) (shk d (j-d) c) := of_decide_eq_true (List.mem_filter.mp hm).2
    have hr := (h.rank _ (by omega : j+s < M.length)).2.1 _ (cl_mem_children hm) cnt.1 cnt.2
    have hx := (output h hh (mem_children (cl_mem_children hm)).2 (hr.trans small)).1
    rw [eqR] at hx
    obtain ⟨ea,ey,_⟩ := psi.inj hx
    by_cases hem : CL (M.take (j+t)) (shk d (j-d) c) = []
    · have hne' : CL M (shk d (j-d) c) ≠ CL (M.take (j+t)) (shk d (j-d) c) := by
        intro h'
        rw [h',hem] at ey
        exact hy'.ne ey.symm
      apply (anc0_of_child (cl_mem_children hm)).trans
      apply growing_list H.std hv _ g.size hne'
      rw [shk,if_pos (by omega)];omega
    have eq := Chain.old_index H.std hv g hc hem
    have hs := Sibling.take (i:=d+t+1) H.std
    have hl : c < (M.take (d+t+1)).length := by rw [List.length_take];omega
    obtain ⟨v,ev⟩ := o_psi_sub (consistent hs.1 hs.2) hl
    rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl),eqL] at ev
    exact (hlt.ne ((ea.trans eq).trans (psi.inj ev).1.symm)).elim





theorem compare (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (g : Chain M d j t)
    (stop : ¬ Anc0 M j (j+t)) (small : r ≤ rk true n) (prev : Before M p rk r) :
    Inside M d j t rk r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro flag s hs hr
    have below : Before M p rk (rk flag (j+s)) := fun nn lt => prev nn (lt.trans hr)
    have inside := ih _ hr (hr.le.trans small) below
    have no (a : Anc0 M (j+s) (j+t)) : False :=
      stop ((anc0_of_take (g.lift.left.tree _ hs)).trans a)
    cases flag with
    | false =>
      apply Chain.sub H hv h g hs (hr.trans_le small) below inside
      intro _ _ fresh _
      obtain ⟨k,hk,_,ha⟩ := new_path H.std fresh (by omega) g.size
      exact (no ((anc0_of_child hk).trans ha)).elim
    | true =>
      apply Chain.out H hv h hh g hs (hr.trans_le small) inside
      intro _ _ need
      exact (no (need_path H hv h hh g hs (hr.trans_le small) need)).elim

end Sealed
#print axioms Sealed.compare


#print axioms Sealed.Chain.sub
#print axioms Sealed.Chain.out
#print axioms Sealed.need_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
