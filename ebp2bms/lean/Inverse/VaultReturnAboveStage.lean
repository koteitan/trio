import Inverse.VaultReturnDeepInduction

/-! # Successor reversals under a strict comparison with equal indices -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {V : T} {L R : List T}

theorem AboveLoss.high_or_prefix (bad : AboveLoss V L R) (large : ∀ e ∈ L, Tall V e) :
    HighLoss V L R ∨ ∃ S, R = L ++ S := by
  induction bad with
  | short _ => exact .inr ⟨_,rfl⟩
  | greater _ gt => exact .inl (.greater (tall_large (large _ List.mem_cons_self) gt.le) gt)
  | skip _ ih =>
    rcases ih (fun _ he => large _ (List.mem_cons_of_mem _ he)) with h|⟨S,rfl⟩
    · exact .inl (.skip h)
    exact .inr ⟨S,rfl⟩

theorem Broad.Stage.no_above_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (sharp : Broad.Sharp M rk (rk true (j+s)))
    (zero : entry M 2 (j+s) = 0)
    (le : (valuation (M.take (d+t+1))).v (d+s) ≤ (valuation M).v (j+s))
    (strict : Anc0 M (d+s) (d+t) → (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s)) :
    ¬ AboveLoss ((valuation M).v (j+s)) (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  intro loss
  obtain ⟨fresh,k,R,er,big⟩ := ctx.extra_above hv h hh loss
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have mem : k ∈ CL M (j+s) := by simp [er]
  have child := cl_mem_children mem
  have path : Anc0 M (j+s) (j+t) := by
    apply growing_list H.std hv (by omega) g.size
    intro e
    have len := congrArg List.length (er.symm.trans e)
    simp at len

  have on := g.left_path H.std ctx.within path
  obtain ⟨c,hc,ha⟩ := child_toward on (by omega) (by omega)
  have lz := (g.same s ctx.within).2.2.trans zero
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := (mem_children hc).1
  have := X.r1s _ _ (mem_children_iff.mp hc).2
  by_cases bot : entry M 2 c = 0
  · rcases ha.le.lt_or_eq with lt|rfl
    · obtain ⟨A,ea⟩ := last_on_path (zero_take hc bot lt) ha
      exact (ctx.strict_slot H hv h hh sharp ea ha).1.ne
        (Broad.Chain.fresh_agree H.std hv g ctx.within fresh ea)
    have peer := ctx.direct_at H hc path
    have late : j+t ≤ k := by
      by_contra! lt
      have ord := cl_sorted M (j+s)
      rw [er] at ord
      exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ (cl_earlier peer mem lt) _ List.mem_cons_self)
    rw [(output h hh (mem_children child).2 ((rank_at_child h mem).trans ctx.small)).1,lev_psi] at big
    apply big.not_ge
    apply ctx.lower_tail H h hh zero mem
    have := child_mid H.std peer child late
    have := X.r0p _ _ (mem_children_iff.mp peer).2
    have := X.r0p _ _ (mem_children_iff.mp hc).2
    have := g.offset H.std
    have := g.same s ctx.within
    have dr := g.drop
    rw [entry_col M (j+t)] at dr
    simp only [TRIO.collt] at dr
    omega
  have up := lt_of_not_ge (fun l => bot (flat_zero H.std lz l hc))
  have top : entry M 2 c = 1 := by have := X.z2 c;omega
  have st := Sibling.take (i:=d+t+1) H.std
  have valid := (hv _ (by omega : d+t+1 < M.length)).1.1
  have ll : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have ll' := o_cl_eq (consistent st.1 st.2) valid ll
  have rr := (output h hh (by omega : j+s < M.length) ctx.small).1
  have gt := strict on
  rw [ll',rr] at gt
  have same := le.antisymm (by simpa only [lev_psi] using lev_le_of_le gt.le)
  rw [same] at gt
  have tall : ∀ e ∈ kids (M.take (d+t+1)) (d+s), Tall ((valuation M).v (j+s)) e := by
    rw [← same]
    intro e he
    obtain ⟨z',hz,rfl⟩ := List.mem_map.mp he
    have ch := cl_mem_children hz
    rw [children_take,List.mem_filter] at ch
    have zl : z' < d+t+1 := of_decide_eq_true ch.2
    have before : z' ≤ c := by
      by_contra! lt
      exact not_anc_sib hc ch.1 lt.ne (anc_between ha z' lt.le (by omega))
    have := X.z2 z'
    have := X.r0p _ _ (mem_children_iff.mp hc).2
    have := X.r0p _ _ (mem_children_iff.mp ch.1).2
    have := X.r1s _ _ (mem_children_iff.mp ch.1).2
    have ord := AQS.sib_colLe X.loc.1 ch.1 hc before
    rw [entry_col M z',entry_col M c] at ord
    simp only [colLe] at ord
    have := ha.le
    apply tall_counted st valid hz
    · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
    rw [entry_take M 2 (by omega)];omega
  rcases loss.high_or_prefix tall with large|⟨S,e⟩
  · exact ctx.no_high_loss H hv h hh sharp zero large
  apply gt.not_ge
  apply psi_le_psi_arg
  exact ordered_le (earlier_row h hh (by omega) ctx.small) (cl_vals (consistent st.1 st.2) valid ll) (.inl ⟨S,e⟩)


#print axioms Broad.Stage.no_above_loss
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
