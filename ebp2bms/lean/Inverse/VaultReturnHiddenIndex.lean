import Inverse.VaultReturnPathIndex

/-! # A strict increase at a forward upgrade changes an earlier counted term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace StrictTake

theorem jump_gain (H : Data M x) (hg : Good3 M (valuation M))
    (hc : c ∈ children M i) (hu : upg M (c-1) = some c) (hx : c < x)
    (inc : (valuation (M.take x)).v c < (valuation M).v c) :
    ∃ k ∈ children M i, Anc0 M k (c-1) ∧ k < c ∧ (valuation (M.take x)).o k < (valuation M).o k := by
  have := (mem_children hc).1
  have := H.len
  have hl : c-1 < x := by omega
  obtain ⟨k,hk,en,_,_⟩ := jump_sib H.inv.r0p hc hu
  have := en.1
  refine ⟨k,hk,en.2.1 _ en.1 le_rfl,by omega,?_⟩
  have hz : entry M 2 (c-1) = 0 := by have := H.inv.z2 (c-1);have := (upg_e12 hu).2;omega
  have ha := en.2.1 _ en.1 le_rfl
  have stop := en.2.2
  have below (t) (ht : k ≤ t) (ha' : Anc0 M t (c-1)) : ¬ Anc0 M t (c-1+1) :=
    fun h => stop ((en.2.1 _ ht ha'.le).trans h)
  apply path H hg H.inv.r12 H.inv.bumpE2 (c-1-k) k (c-1) le_rfl hl.le ha
    (fun _ => ne_of_e2z hz) _ (fun _ h => below _ h.le) _ (by omega)
  · intro _
    apply of_sub H hg hl
    have st := Sibling.take (i:=x) H.std
    have hm : c-1 < (M.take x).length := by rw [lenT H.len];omega
    have he := (upg_e12 hu).1
    have a := v_upg_eq (consistent H.std.1 H.std.2) (by omega : c-1 < M.length)
      he hz hu (vOpt_ot hg (by omega)) (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
    have b := v_upg_eq (consistent st.1 st.2) hm (by rwa [entry_take M 1 hl])
      (by rwa [entry_take M 2 hl]) (show upg (M.take x) (c-1) = some c by
        rwa [upg_take M (by omega)]) (vOpt_ot H.pre hm) (fun _ _ _ _ h => H.pre.ot_o _ (mem_children h).2)
    rwa [a,b]
  intro e he hle
  exact (stop (anc_between (anc0_of_child he) _ (by omega) (by omega))).elim

theorem hidden_index (H : Data M x) (hg : Good3 M (valuation M))
    (same : ∀ k ∈ CL (M.take x) i, k < b → (valuation (M.take x)).o k = (valuation M).o k)
    (hc : c ∈ children M i) (hu : upg M (c-1) = some c) (hx : c < x) (hb : c ≤ b) :
    (valuation (M.take x)).v c = (valuation M).v c := by
  have mono := (Truncation.erase H.std H.len hg H.pre.ot_o).2
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    apply (mono c hx).2.eq_of_not_lt
    intro inc
    obtain ⟨k,hk,anc,lt,gt⟩ := jump_gain H hg hc hu hx inc
    have st := Sibling.take (i:=x) H.std
    have kn : ¬ Counted M i k := by
      intro cnt
      have he : k ∈ CL (M.take x) i := by
        apply List.mem_filter.mpr
        have hi := (mem_children hk).1
        refine ⟨by rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true (by omega)⟩,
          decide_eq_true ?_⟩
        unfold Counted
        rw [col_take M (by omega),bump_take M (by omega),ASib.topped_take_of_sib hk hc lt hx.le]
        refine ⟨cnt.1,fun h => cnt.2 ⟨?_,h.2⟩⟩
        obtain ⟨z,hl,he⟩ := (isUpg_take M (by have := H.len;omega) k).mp h.1
        exact List.any_eq_true.mpr ⟨z,List.mem_range.mpr (by have := upg_lt_len he;omega),decide_eq_true he⟩
      exact gt.ne (same _ he (lt.trans_le hb))
    have ne : col M k ≠ Ytosk.bump M i := fun h =>
      no_jump_after_bump H.inv.r0p H.inv.z2 H.inv.bumpE2 hk h hc hu anc
    obtain ⟨up,top⟩ := (not_counted_iff kn).resolve_left ne
    have ev := ih k lt hk (upg_prev_of_topped H.inv.uat up top).2 (by omega) (lt.le.trans hb)
    have em : CL M k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d hd
      have cnt : Counted M k d := of_decide_eq_true (List.mem_filter.mp hd).2
      exact cnt.1 (bump_of_topped H.std (cl_mem_children hd) top)
    obtain ⟨A,ha⟩ := cl_prefix H.len H.inv.r0p H.inv.z2 H.inv.sibDec H.inv.z1c H.inv.uat (by omega : k < x)
    rw [em,eq_comm,List.append_eq_nil_iff] at ha
    rw [o_cl_eq (consistent H.std.1 H.std.2) hg (mem_children hk).2,
      o_cl_eq (consistent st.1 st.2) H.pre (by rw [lenT H.len];omega : k < (M.take x).length),
      em,ha.1,ev] at gt
    exact (lt_irrefl _ gt)
end StrictTake

#print axioms StrictTake.hidden_index
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
