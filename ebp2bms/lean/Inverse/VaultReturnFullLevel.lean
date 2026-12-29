import Inverse.VaultReturnDouble

/-! # The last shared child lies strictly before the selected return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L B P : List T} {w : T}

theorem shift_level {V U e : T} (v : isOT V = true) (u : isOT U = true)
    (vu : V < U) (he : isOT e = true)
    (lt : shf V U U < lev w) (ge : w ≤ sh V U e) : U < lev e := by
  have low := lev_le_of_le ge
  have lower := shf_lt_shf v u vu.le v u le_rfl vu
  rw [shf_self] at lower
  cases e with
  | z => rw [sh_z] at low; exact (lt.not_ge (low.trans (z_le _))).elim
  | psi s e r =>
    rw [lev_psi]
    by_cases vs : V < s
    · rw [sh_psi_gt vs,lev_psi] at low
      by_contra! le
      rcases le.lt_or_eq with h|rfl
      · exact (lt.trans_le low).not_ge (shf_lt_shf v u vu.le (isOT_sub he) u vs.le h).le
      exact lt.not_ge low
    rw [sh_psi_le vs,lev_psi] at low
    exact (vs (vu.trans (lower.trans (lt.trans_le low)))).elim

theorem LastRise.full_level (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ D c, CL (M.take (i+t)) i = D ++ [c] ∧ D.length = P.length ∧ c < k ∧
      (valuation M).v a < (valuation (M.take (i+t))).v c ∧
      (valuation (M.take (i+t))).o c < w ∧
      w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+t))).o c) := by
  obtain ⟨D,c,he,dl,lt,le⟩ := last.full_source H hv h hh hy hr v ge miss
  have sm := last.path.rank.trans_lt hr
  have hi := last.heart.before.trans last.size
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans sm)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have ow := h.sub _ last.size sa
  have := last.heart.before
  have := v.long
  have := v.finish.size
  have cut : i+t < M.length := by omega
  have st := Sibling.take (i:=i+t) H.std
  have good := (hv _ cut).1.1
  have hc : c ∈ CL (M.take (i+t)) i := by simp [he]
  have hl := (mem_children (cl_mem_children hc)).2
  have big := shift_level ou ow (strict_guard h last.heart.guard last.heart.before.ne' sa)
    (good.ot_o _ hl) (last.double H hv h hr (by omega)) le
  rw [o_cl_eq (consistent st.1 st.2) good hl,lev_psi] at big
  obtain ⟨R,full,_⟩ := extend H.std hv cut.le he
  have ck := last.toVisit.after h hh sm full dl.le
  refine ⟨D,c,he,dl,lt_of_le_of_ne ck ?_,big,lt,le⟩
  intro eq
  subst c
  rw [last.value] at big
  rw [List.length_take] at hl
  have := H.len
  have sk := (h.rank _ (mem_children (cl_mem_children last.child)).2).1.trans
    ((rank_at_child h last.child).trans sm)
  exact big.not_ge ((prior_v_le H.std hv (by omega) (by omega : i+t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : k < p)).2 sk))


#print axioms LastRise.full_level
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
