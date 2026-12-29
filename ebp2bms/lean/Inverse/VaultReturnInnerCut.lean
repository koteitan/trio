import Inverse.VaultReturnLowExclude

/-! # Unchanged internal outputs are fixed even if the cut itself is an upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem ExitPoint.cut_growth (f : ExitPoint M i d c) (hl : c+1 < M.length) (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hz : entry M 2 i = 0) (br : HighBranch M i x) (le : c+1 ≤ x) :
    (valuation (M.take (c+1))).v c < (valuation M).v c := by
  have := f.path.le
  have := (mem_children f.child).1
  obtain ⟨md,top⟩ := br.high d f.child (by omega)
  have mid : entry M 1 i < entry M 1 d := by omega
  have hp := par1_of_child (mem_children_iff.mp f.child).2 mid
  have root := read_prefix hs hv (by omega : d < c+1) (by omega : i < d) hl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  obtain ⟨k,child,kl,jump⟩ : ∃ k ∈ children M i, k ≤ x ∧ upg M c = some k := by
    by_cases deep : Anc0 M d (c+1)
    · exact ⟨d,f.child,by omega,f.jump hs hz md top hl deep⟩
    have hc : c+1 ∈ children M i := by
      rw [← Nat.add_sub_of_le (show i ≤ c by omega)]
      apply branch_boundary (x:=i) (m:=d-i) (l:=c-i)
      all_goals simp only [Nat.add_sub_of_le (show i ≤ d by omega),
        Nat.add_sub_of_le (show i ≤ c by omega)]
      · exact f.child
      · exact f.path
      · exact anc_between br.path _ (by omega) le
      · exact hl
      exact deep
    obtain ⟨hi,bot⟩ := br.high _ hc le
    have X := (sInvXJ_std hs.1 hs.2).1
    have := T0H10Core.par1_row_eq_succ X.r1s f.par
    refine ⟨_,hc,le,?_⟩
    unfold upg
    rw [if_neg (by have := f.bot;omega),f.par]
    exact if_pos ⟨par1_of_child (mem_children_iff.mp hc).2 (by omega),by
      rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hc).2,hz,bot,hi];simp [this]⟩
  obtain ⟨high,bot⟩ := br.high _ child kl
  obtain ⟨W,_,level,lo⟩ := branch_level hs hg child (by omega) bot
  have st := Sibling.take (i:=c+1) hs
  have ot := hg.ot_v i (by omega)
  have := par1_entry_lt f.par
  have eq := v_upg_eq (consistent hs.1 hs.2) (by omega : c < M.length) (by omega) f.bot jump (vOpt_ot hg (by omega : c < M.length))
    (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
  have cp : c < (M.take (c+1)).length := by rw [List.length_take];omega
  have last : upg (M.take (c+1)) c = none := by unfold upg;rw [if_pos (by rw [List.length_take];omega)]
  rw [(consistent st.1 st.2 _ cp).2,vRhs,entry_take M 1 (by omega),entry_take M 2 (by omega),
    if_neg (by omega),if_pos f.bot,par_take M 1 _ (by omega),f.par,last,eq,level]
  change sf (add ((valuation (M.take (c+1))).v i) one) < _
  rw [root,sf_ot (isOT_add ot isOT_one)]
  exact add_lt_add_left _ ((by decide : one < omega one).trans_le lo)

theorem still_in_branch (child : d ∈ children M i) (endPath : Anc0 M d c) (hl : c+1 < M.length)
    (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (le : c+1 ≤ x) (hz : entry M 2 i = 0)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation (M.take (c+1))).v d) =
      (valuation (M.take (c+1))).v d)
    (path : Anc0 M d k) (nb : TNB (M.take (c+1)) k) (g : TRIO.le1 (M.take (c+1)) i k) :
    ((valuation (M.take (c+1))).o k = (valuation M).o k →
      sh ((valuation M).v i) U ((valuation (M.take (c+1))).o k) = (valuation (M.take (c+1))).o k) ∧
    ((valuation (M.take (c+1))).v k = (valuation M).v k →
      shf ((valuation M).v i) U ((valuation (M.take (c+1))).v k) = (valuation (M.take (c+1))).v k) := by
  let N := M.take (c+1)
  have st : standard N := Sibling.take (i:=c+1) hs
  obtain ⟨rk,hr⟩ := rk_std st.1 st.2
  obtain ⟨X,J⟩ := sInvXJ_std st.1 st.2
  have good := (hv _ hl).1.1
  have dc := endPath.le
  have id := (mem_children child).1
  obtain ⟨mid,top⟩ := br.high _ child (by omega)
  have old : d ∈ children N i := by
    unfold N;rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩
  have pd : Ytosk.par N 0 d = some i := (mem_children_iff.mp old).2
  have mid' : entry N 1 d = entry N 1 i+1 := by
    unfold N;rw [entry_take M 1 (by omega),entry_take M 1 (by omega),mid]
  have top' : entry N 2 d = 1 := by unfold N;rw [entry_take M 2 (by omega),top]
  have zero : entry N 2 i = 0 := by unfold N;rw [entry_take M 2 (by omega),hz]
  have root := read_prefix hs hv (by omega : d < c+1) id hl.le
    (.inl (par1_of_child pd (show entry N 1 i < entry N 1 d by omega)))
  have size : c+1 = N.length := by unfold N;rw [List.length_take];omega
  have link : Anc0 N d c := anc0_to_take endPath (by omega : c < c+1)
  have node := local_guard st good old (anc0_to_take path (by have := g.2.1;rw [List.length_take] at this;omega : k < c+1)) nb g
  have above := guard_high st good g (id.trans_le path.le)
  rw [← root] at lt fix ⊢
  suffices base : ∀ z, LocalNode N i d z → Ytosk.par N 1 z = some i →
      (valuation N).v z = (valuation M).v z →
      shf ((valuation N).v i) U ((valuation N).v z) = (valuation N).v z by
    have both := local_still hs hv hg hl hr ((anc0_of_child old).trans link)
      size zero old u lt base (rk true k) k node
    exact ⟨both.1 le_rfl,both.2 (hr k g.2.1).1.le above⟩
  intro z node par same
  have dz := node.inside.le
  have zl := node.size
  by_cases bot : entry N 2 z = 0
  · have ne : d ≠ z := by rintro rfl;omega
    have zc : z ≠ c := by
      rintro rfl
      unfold N at par bot
      rw [par_take M 1 _ (by omega)] at par
      rw [entry_take M 2 (by omega)] at bot
      have ex : ExitPoint M i d _ := ⟨child,endPath,par,bot⟩
      exact (ex.cut_growth hl hs hv hg hz br le).ne same
    have z' := anc_between link (z+1) (by omega) (by omega)
    have := anc0_e0_lt z' (by omega)
    have depth : entry N 0 d = entry N 0 i+1 := X.r0p _ _ pd
    have := par1_entry_lt par
    have := (par1_facts par).2.2.2 d (anc0_of_child old) node.inside id.ne' ne
    have jump := upg_of_anc_target (by omega : z+1 < N.length) (by omega) bot par
      (par1_of_child pd (by omega)) (by
        rw [col_eq_entries,depth,zero,top',show entry N 1 d = entry N 1 z by omega])
      node.inside ne (by omega)
    have eq := v_upg_eq (consistent st.1 st.2) zl (by omega) bot jump (vOpt_ot good zl)
      (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
    rw [eq];exact fix
  have pc := p1r_child X J ((anc0_of_child old).trans node.inside)
    (id.trans_le dz) par bot node.clear
  have eq : d = z := by
    by_contra ne
    exact id.not_ge (anc0_par node.inside ne pc).le
  exact eq ▸ fix




#print axioms ExitPoint.cut_growth
#print axioms still_in_branch
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
