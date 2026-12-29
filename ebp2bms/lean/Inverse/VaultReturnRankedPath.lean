import Inverse.VaultReturnRankedBump

/-! # Strict propagation along the prefix column path using only lower calls -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace StrictTake

theorem ranked_last (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true x < rk true n) {A : List Nat}
    (he : CL (M.take p) x = A ++ [c])
    (step : rk true c < rk true x → (valuation (M.take p)).o c < (valuation M).o c) :
    (valuation (M.take p)).o x < (valuation M).o x := by
  have hm : c ∈ CL (M.take p) x := by simp [he]
  have hsize := (mem_children (cl_mem_children hm)).2
  have hxp := (mem_children (cl_mem_children hm)).1.trans hsize
  have hc := hsize
  rw [lenT H.len] at hc
  have hl := H.len
  have hx := (mem_children (cl_mem_children hm)).1
  have hs := Sibling.take (i:=p) H.std
  have old := consistent hs.1 hs.2
  obtain ⟨R,er,eq,ev⟩ := extend_step H he
  have mem : c ∈ CL M x := by simp [er]
  have lt := step (rank_at_child h mem)
  have hlx : x < M.length := by omega
  obtain ⟨eo,terms⟩ := output h hh hlx hr
  obtain ⟨_,w,b,ew⟩ := terms _ mem
  have sorted : Row ((CL M x).map (valuation M).o) :=
    ⟨List.forall_mem_map.mpr terms,hh _ hlx hr⟩
  rw [o_cl_eq old H.pre hxp,eo,ev]
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨rfl,?_⟩
  apply Divergence.compare sorted (cl_vals old H.pre hxp)
  refine ⟨A.map (valuation M).o,R.map (valuation M).o,[(valuation (M.take p)).o c],w,b,
    by rw [er,List.map_append,List.map_cons,ew],
    by rw [he,List.map_append,List.map_singleton,eq],?_⟩
  intro a z' hm'
  have e := List.mem_singleton.mp hm'
  refine ⟨e.trans_lt (lt.trans_eq ew),?_⟩
  intro hy _ ha
  rcases bare H hc e.symm ew with h|h
  · subst z';exact ((z_le _).not_gt hy).elim
  exact (ha.ne h).elim


theorem ranked_path (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    {f : ColCall} (path : ColPath (M.take p) f (false,c))
    (hr : rk f.1 f.2 < rk true n)
    (inc : rk false c < rk true n → (valuation (M.take p)).v c < (valuation M).v c) :
    valB (valuation (M.take p)) f.1 f.2 < valB (valuation M) f.1 f.2 := by
  have := H.len
  have st := Sibling.take (i:=p) H.std
  have old := consistent st.1 st.2
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact inc hr
  | @head f g e _ ih =>
    cases e with
    | counted hi eq =>
      exact ranked_last H h hh hr eq (fun sm => ih (sm.trans hr))
    | @uncounted i hi _ =>
      have hl : i < M.length := by rw [lenT H.len] at hi;omega
      change (valuation (M.take p)).o i < (valuation M).o i
      rw [o_cl_eq old H.pre hi,(output h hh hl hr).1]
      exact psi_lt_psi_z_iff.mpr (.inl (ih ((h.rank i hl).1.trans hr)))
    | @upgrade i k hi e₁ e₂ hu =>
      have ip : i < p := by rwa [← lenT H.len]
      have hl : i < M.length := by omega
      change (valuation (M.take p)).v i < (valuation M).v i
      rw [v_upg_eq old hi e₁ e₂ hu (vOpt_ot H.pre hi) (fun _ _ _ _ hk => H.pre.ot_o _ (mem_children hk).2)]
      rw [entry_take M 1 ip] at e₁
      rw [entry_take M 2 ip] at e₂
      have jump := (upg_of_take hu).2
      rw [upgraded h hl hr e₁ e₂ jump]
      exact ih ((((h.rank i hl).2.2 e₁).2.1 e₂ k jump).trans hr)
    | bump hi e₁ e₂ ch ec tail row =>
      exact ranked_bump H h hh hi hr e₁ e₂ ch ec tail row (fun sm => ih (sm.trans hr))

theorem ranked_hidden (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n)
    (same : ∀ k ∈ CL (M.take p) i, k < c → (valuation (M.take p)).o k = (valuation M).o k)
    (hc : c ∈ children M i) (hu : upg M (c-1) = some c) (hx : c < p) :
    (valuation (M.take p)).v c = (valuation M).v c := by
  have st := Sibling.take (i:=p) H.std
  have := (mem_children hc).1
  have hm : c ∈ children (M.take p) i := by
    rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true hx⟩
  obtain ⟨d,hd,lt,_,path⟩ := previous (sInvXJ_std st.1 st.2).1 hm
    (by rwa [upg_take M (by omega)])
  obtain ⟨A,eq⟩ := cl_prefix H.len H.inv.r0p H.inv.z2 H.inv.sibDec H.inv.z1c H.inv.uat (by omega : i < p)
  have mem : d ∈ CL M i := by rw [eq];exact List.mem_append_left _ hd
  by_contra ne
  apply ne_of_lt _ (same _ hd lt)
  exact ranked_path H h hh path ((rank_at_child h mem).trans hr)
    (fun sm => lt_of_le_of_ne ((grow H h hh hx).2 sm) ne)

end StrictTake

#print axioms StrictTake.ranked_path
#print axioms StrictTake.ranked_hidden
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
