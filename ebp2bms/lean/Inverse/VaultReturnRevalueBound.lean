import Inverse.VaultReturnRevalueWeight

/-! # Only references to the root need an independent bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {ρ : Valn}

theorem Revalue.bound (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hp : p < M.length) (f : Revalue (M.take p) x ρ) (hd : d ∈ children (M.take p) x)
    (lower : ∀ j, Anc0 (M.take p) d j → j < (M.take p).length → TNB (M.take p) j →
      (valuation (M.take p)).o j ≤ ρ.o j ∧ (valuation (M.take p)).v j ≤ ρ.v j)
    (low : ∀ j, Anc0 (M.take p) d j → j < (M.take p).length → TNB (M.take p) j →
      ¬ TRIO.le1 (M.take p) x j → FitsV M p ρ j)
    (base : ∀ j, LocalNode (M.take p) x d j → par (M.take p) 1 j = some x → FitsV M p ρ j)
    (path : Anc0 (M.take p) d c) (hl : c < (M.take p).length) (nb : TNB (M.take p) c) :
    FitsO M p ρ c ∧ FitsV M p ρ c := by
  have st := Sibling.take (i:=p) hs
  obtain ⟨rk,hr⟩ := rk_std st.1 st.2
  have good := (hv _ hp).1.1
  have old := consistent st.1 st.2
  have full := consistent hs.1 hs.2
  have xd := (mem_children hd).1
  suffices ∀ n j, Anc0 (M.take p) d j → j < (M.take p).length → TNB (M.take p) j →
      (rk true j ≤ n → FitsO M p ρ j) ∧ (rk false j ≤ n → FitsV M p ρ j) by
    have pair := this (rk true c) c path hl nb
    exact ⟨pair.1 le_rfl,pair.2 (hr _ hl).1.le⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j path len nb
    have rank := hr _ len
    have xj := xd.trans_le path.le
    have floor := lower j path len nb
    constructor
    · intro hn
      apply f.output hs hv hg hp xj len floor.1 ((ih _ (rank.1.trans_le hn) _ path len nb).2 le_rfl)
      intro k mem
      have ch := cl_mem_children mem
      have hc := (mem_children ch).2
      have cnt : Counted (M.take p) j k := of_decide_eq_true (List.mem_filter.mp mem).2
      have nk : TNB (M.take p) k := by
        intro i hi
        rw [(mem_children_iff.mp ch).2] at hi;cases hi;exact cnt.1
      have pair := ih _ ((rank.2.1 _ ch cnt.1 cnt.2).trans_le hn) _
        (path.trans (anc0_of_child ch)) hc nk
      exact ⟨pair.1 le_rfl,pair.2 (hr _ hc).1.le⟩
    intro hn
    by_cases gd : TRIO.le1 (M.take p) x j
    case neg => exact low _ path len nb gd
    have node := local_guard st good hd path nb gd
    obtain ⟨m,par,gm⟩ := le1_par1_down gd xj.ne'
    rcases (row_one gm).le.eq_or_lt with rfl|lt
    · exact base j node par
    have pos : entry (M.take p) 1 j ≠ 0 := by have := par1_entry_lt par;omega
    have dec := rank.2.2 pos
    obtain ⟨pm,above⟩ := node.parent st hd par lt
    have jl : j < p := by rw [List.length_take] at len;omega
    have mj := par_lt _ _ _ _ par
    have root := read_prefix hs hv jl mj hp.le (.inl par)
    have fix := ((ih _ ((dec.1 _ par).trans_le hn) _ pm.inside pm.size pm.clear).2 le_rfl).fixed root.symm
    have ot := good.ot_v _ pm.size
    have up := (prior_v_le hs hv jl (by omega : p ≤ M.length-1) (by omega)).trans
      ((Truncation.erase hs (by omega : M.length-1+1 = M.length) hg
        (hv _ (by omega)).1.1.ot_o).2 j (by omega)).2
    by_cases bot : entry (M.take p) 2 j = 0
    · cases jump : upg (M.take p) j with
      | none =>
        apply interposed floor.2 up
        left
        rw [f.plain _ xj len _ lt par bot jump,fix,← root,(old _ len).2,vRhs,if_neg pos,
          if_pos bot,jump,par]
        exact (sf_ot (isOT_add ot isOT_one)).symm
      | some k =>
        have pk := node.target st hd par lt jump
        have last := (ih _ ((dec.2.1 bot k jump).trans_le hn) _ pk.inside pk.size pk.clear).2 le_rfl
        have eq := v_upg_eq old len pos bot jump (vOpt_ot good len)
          (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
        have eq' := f.jump j xj len k (xd.le.trans pk.inside.le) jump
        rw [entry_take M 1 jl] at pos
        rw [entry_take M 2 jl] at bot
        have new := v_upg_eq full (jl.trans hp) pos bot (upg_of_take jump).2
          (vOpt_ot hg (jl.trans hp)) (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
        rw [FitsV,eq,eq',new]
        exact last
    have w := f.weight hs hv hg hp xj bot (by
      intro a ch e k sub
      have pk := node.under st good hr (guard_high st good gd xj) par above.le ch e sub
      exact (ih _ ((dec.2.2 bot _ ch e _ sub).trans_le hn) _ pk.inside pk.size pk.clear).1 le_rfl)
    have pieces : Pieces (blocks (M.take p) (valuation (M.take p)) j) :=
      pieces_iff.mpr (fun _ _ _ _ h => single_o old good (mem_children h).2)
    have more : Pieces (blocks M (valuation M) j) :=
      pieces_iff.mpr (fun _ _ _ _ h => single_o full hg (mem_children h).2)
    apply interposed floor.2 up
    rw [f.top _ xj len _ lt par bot,fix,subscript old len pos bot par ot pieces,
      ← bump_weight pieces,root]
    rw [par_take M 1 _ jl] at par
    rw [entry_take M 1 jl] at pos
    rw [entry_take M 2 jl] at bot
    rw [subscript full (jl.trans hp) pos bot par (by rwa [← root]) more,← bump_weight more]
    exact w.imp (congrArg _) (add_lt_add_left _)


#print axioms Revalue.bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
