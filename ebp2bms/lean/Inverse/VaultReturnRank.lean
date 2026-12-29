import Inverse.VaultReturnDiff

/-! # Local sibling comparisons along the evaluation order

The proofs in VaultWalk use Twins on the whole matrix. This version
carries the rank of the left subscript along every path. The comparison
can then be supplied by the shorter matrix and growth at smaller ranks.
In particular no lower bound for an unfinished left call is assumed.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked
open T Relation Groups Forest V3Main.SeedPF ACpF
open Principal (standard)
variable {M : Mat} {d e i j n p r m g k q : Nat} {x y a b s t u v w : T}
  {ρ : Valn} {rk : Bool → Nat → Nat}

def LocalOrder (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i : Nat) :=
  ∀ {m d j}, d ∈ children M m → j ∈ children M m → d < j →
    entry M 1 m < entry M 1 j → entry M 2 j = 1 →
    rk false d < rk true i → rk false j < rk true i → ρ.v j ≤ ρ.v d

/-- The anchor is reached through a weak parent or a direct upgrade.
The equal-middle, positive-bottom case is excluded by spine_of. -/
theorem spine_rank {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hR0 : R0P M) (hZ2 : Z2 M) (hBE : BumpE2 M) (hJ : RowJ M)
    {i : Nat} (h : Ready M ρ rk i)
    {r k : Nat} (hrM : r < M.length) {m : Nat}
    (hm1 : par M 1 r = some m) (hmk : par M 1 k = some m)
    (hcol : col M k = (entry M 0 m + 1, entry M 1 r, entry M 2 m + 1))
    (hUAB : ∀ y ∈ children M k, col M y = bump M k → ¬ Anc0 M y r) :
    ∀ y, Anc0 M k y → Anc0 M y r → y ≠ r →
      rk false k ≤ rk false y := by
  have hpf := t0s_par1_facts hm1
  have hpk := t0s_par1_facts hmk
  have hek1 : entry M 1 k = entry M 1 r := e1_of_col hcol
  have hek0 : entry M 0 k = entry M 0 m + 1 := e0_of_col hcol
  have hek2 : entry M 2 k = entry M 2 m + 1 := e2_of_col hcol
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro hky hyr hyr'
  by_cases hyk : y = k
  · subst hyk; exact le_rfl
  have hkyl : k < y := lt_of_le_of_ne hky.le (Ne.symm hyk)
  have hyrl : y < r := lt_of_le_of_ne hyr.le hyr'
  have hmy : Anc0 M m y := Anc0.trans hpk.1 hky
  have hym : y ≠ m := by have := hpk.2.1; omega
  have he1y : entry M 1 r ≤ entry M 1 y := hpf.2.2.2 y hmy hyr hym hyr'
  rcases Nat.lt_or_ge (entry M 1 k) (entry M 1 y) with hlt | hge
  · -- a larger row 1: through `P_1`
    obtain ⟨m', hm', hkm', hAkm'⟩ := par1_near hky (Ne.symm hyk) hlt
    have hm'y := t0s_par1_facts hm'
    have hm'r : Anc0 M m' r := Anc0.trans hm'y.1 hyr
    have hIH := (ih m' hm'y.2.1 hAkm' hm'r (by have := hm'y.2.1; omega))
    have hj : y < M.length := by omega
    have hy1 : entry M 1 y ≠ 0 := by omega
    have he := ((h.rank _ hj).2.2 hy1).1 m' hm'
    exact (hIH.trans_lt he).le
  · have heq : entry M 1 y = entry M 1 k := by omega
    have h2y := hZ2 y
    rcases Nat.lt_or_ge (entry M 2 y) 1 with h20 | h21
    · -- row 2 is `0`: `upg(y) = k`
      have h20 : entry M 2 y = 0 := by omega
      have hy1 : entry M 1 y ≠ 0 := by have := hpf.2.2.1; omega
      have hm1y : par M 1 y = some m := by
        rw [par1_some_iff]
        refine ⟨mem_ancL_of_anc hmy (Ne.symm hym), by have := hpf.2.2.1; omega, fun w hw hmw => ?_⟩
        have hwy := anc0_of_mem_ancL hw
        have hwyl := mem_ancL_lt hw
        have := hpf.2.2.2 w (anc_between hmy w (le_of_lt hmw) (le_of_lt hwyl)) (Anc0.trans hwy hyr)
          (by omega) (by omega)
        omega
      have hy0 : entry M 0 (y + 1) = entry M 0 y + 1 := hR0 _ _ (child_succ hyr hyr')
      have hky0 := anc0_e0_lt hky (Ne.symm hyk)
      have hu' : upg M y = some k :=
        upg_of_anc_target (by omega) hy1 h20 hm1y hmk (by rw [hcol, heq, hek1]) hky (Ne.symm hyk)
          (by omega)
      exact (((h.rank y (by omega)).2.2 hy1).2.1 h20 k hu').le
    exact ((spine_of hR0 hZ2 hBE hJ h hrM hm1 hmk hcol hUAB y hky hyr hyr').1
      hyk heq (by omega)).elim

theorem anchor_before (ha : Anchor M j m k) (h : Ready M ρ rk i) (I : SInv M)
    (ht : LocalOrder M ρ rk i) (hu : upg M j = some (j+1)) (hj : rk false j < rk true i)
    (hk : rk false k < rk true i) :
    ρ.v j ≤ ρ.v k := by
  have he := ha.eq.symm.trans ha.shape
  have hl := (mem_children ha.right).2
  have he' := e2_of_col he
  have hf := e1_of_col he
  have hm := par1_entry_lt ha.par
  rw [upgraded h (by omega) hj (upg_e12 hu).1
    (by have := (upg_e12 hu).2;have := I.z2 j;omega) hu]
  exact ht ha.left ha.right (by have := ha.earlier;omega)
    (by omega) (by have := I.z2 (j+1);omega) hk
    ((((h.rank j (by omega)).2.2 (upg_e12 hu).1).2.1
      (by have := (upg_e12 hu).2;have := I.z2 j;omega) _ hu).trans hj)

theorem anchor_le (ha : Anchor M j m k) (h : Ready M ρ rk i) (X : SInvX M) (J : RowJ M)
    (ht : LocalOrder M ρ rk i) (hu : upg M j = some (j+1)) (hl : rk false j < rk true i)
    (hj : j ∈ children M q) (hn : ¬ (q ∈ children M k ∧ col M q = bump M k))
    (hd : Anc0 M k d) (hdq : Anc0 M d q) (hr : rk false d < rk true i) : ρ.v j ≤ ρ.v d := by
  have I := X.toSInv
  have h₁ := (mem_children hj).1
  have hs := spine_of I.r0p I.z2 I.bumpE2 J h (mem_children hj).2 ha.par ha.same ha.shape
    (ha.clear hu X hj hn) d hd (hdq.trans (anc0_of_child hj)) (hdq.le.trans_lt h₁).ne
  have hkr := spine_rank I.r0p I.z2 I.bumpE2 J h (mem_children hj).2 ha.par ha.same ha.shape
    (ha.clear hu X hj hn) d hd (hdq.trans (anc0_of_child hj)) (hdq.le.trans_lt h₁).ne
  exact (anchor_before ha h I ht hu hl (hkr.trans_lt hr)).trans (hs.2 hr)

theorem next_le (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j) (hu : upg M j = some (j+1)) :
    ρ.v j ≤ ρ.v d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨m,k,ha⟩ := anchor X hu
  have hd' := cl_mem_children hd
  have hj' := cl_mem_children hj
  have hpd := (mem_children_iff.mp hd').2
  have hpj := (mem_children_iff.mp hj').2
  have hki := anc0_par ha.above ha.earlier.ne hpj
  have hkd := hki.trans (anc0_of_child hd')
  have hke := e1_of_col ha.shape
  have hh := AC2.sib_le_lt X.toSInv.sibDec hd' hj' hdj
  rw [col_eq_entries,col_eq_entries,X.r0p _ _ hpj,X.r0p _ _ hpd] at hh
  unfold colLe at hh;dsimp only at hh
  have he : entry M 1 j ≤ entry M 1 d := by omega
  have hne : ¬ (i ∈ children M k ∧ col M i = bump M k) := by
    rintro ⟨hi,hb⟩
    have hl := (X.loc.2.2.2 k i d hi hb hd' (by omega)).2.2.1
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hl
    have hs := children_sorted M i
    rw [hA] at hj' hs
    rcases List.mem_append.mp hj' with hm|hm
    · exact hdj.not_gt ((List.pairwise_append.mp hs).2.2 _ hm d (by simp))
    exact hdj.ne (List.mem_singleton.mp hm).symm
  have hm := (mem_children hd').2
  have hkv := (h.child hj).1
  have hdv := (h.child hd).1
  rcases lt_or_eq_of_le he with hlt|he
  · obtain ⟨n,hn,_,hkn⟩ := par1_near hkd
      (hki.le.trans_lt (mem_children hd').1).ne (by omega)
    have hni := anc0_par (anc0_of_par M 1 n d hn) (par_lt _ _ _ _ hn).ne hpd
    have hn' := (((h.rank d hm).2.2 (by omega)).1 n hn).trans hdv
    exact (anchor_le ha h X J ht hu hkv hj' hne hkn hni hn').trans
      (h.higher _ _ _ le_rfl hdv hm (by omega) hn).le
  have h₂ : entry M 2 d = 0 := by
    by_contra h₂
    have := row_two hs hd h₂
    have := (forward hs hj' hu).1
    omega
  have hpm : par M 1 d = some m := by
    rw [par1_find,ancL_eq hpd,← he,← ancL_eq hpj,← par1_find]
    exact ha.par
  have h₁ : entry M 1 d ≠ 0 := by rw [← he];exact (upg_e12 hu).1
  have hkd' := hki.le.trans_lt (mem_children hd').1
  have hk' := anc_between ha.above (d+1) (by omega) (by omega)
  have hk₀ := anc0_e0_lt hk' (by omega)
  have := e0_of_col ha.shape
  have hdU := upg_of_anc_target (by have := (mem_children hj').2;omega) h₁ h₂ hpm ha.same
    (by rw [ha.shape,he]) hkd hkd'.ne (by omega)
  rw [upgraded h hm hdv h₁ h₂ hdU]
  exact anchor_before ha h X.toSInv ht hu hkv ((((h.rank d hm).2.2 h₁).2.1 h₂ _ hdU).trans hdv)

theorem subs (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j) : ρ.v j ≤ ρ.v d := by
  by_cases hu : upg M j = some (j+1)
  · exact next_le h hs ht hd hj hdj hu
  by_cases h₂ : entry M 2 j = 0
  · exact flat h hs hd hj hdj hu h₂
  have X := (sInvXJ_std hs.1 hs.2).1
  exact ht (cl_mem_children hd) (cl_mem_children hj) hdj (row_two hs hj h₂)
    (by have := X.z2 j;omega) (h.child hd).1 (h.child hj).1

theorem pairs (H : Data M p) (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (ht : LocalOrder M (valuation M) rk i) (heq : Ties M p i) : Pairs M p i := by
  intro A d j C he hc hi
  have hd : d ∈ CL M i := by simp [he]
  have hj : j ∈ CL M i := by simp [he]
  have hs := cl_sorted M i
  rw [he] at hs
  have hdj := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 j (by simp)
  have hv := subs h H.std ht hd hj hdj
  rcases hc with ⟨hjp,⟨_,hp,hn⟩|⟨hC,hm,hx,_⟩⟩
  · exact fresh_pair H h hh he hn hp hv
  obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hj)).2
  obtain ⟨w,hw⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hd)).2
  rw [sf_ot (h.child hj).2.1] at hy
  rw [sf_ot (h.child hd).2.1] at hw
  rw [hy,hw]
  rcases lt_or_eq_of_le hv with hl|hl
  · exact (psi_lt_psi_z_iff.mpr (.inl hl)).le
  rw [hl]
  apply psi_le_psi_arg
  by_cases hn : CL M j = []
  · rw [leaf_y h hj hy hn];exact z_le _
  have hu : upg M j ≠ some (j+1) := fun he => hn (forward H.std (cl_mem_children hj) he).2
  have hcol := of_not_not fun he => (different h H.std hd hj hdj hu he).ne hl
  exact heq A d j C he hjp hC hm hx (hi hm) hcol hl.symm hu hn y w hy hw

/-! ## Exits, returns and the two sources of a component -/

theorem low (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hm : rk false m < rk true i) (hq : q ∈ children M m)
    (hb : d ∈ children M q) (he : col M d = bump M q) (hc : k ∈ children M d)
    (hr : rk false k < rk true i) (hl : entry M 1 k < entry M 1 q) : ρ.v k ≤ ρ.v m := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hdk := (mem_children_iff.mp hc).2
  have hqd := (mem_children_iff.mp hb).2
  have hmq := (mem_children_iff.mp hq).2
  have hd := bump_e1 he
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne hdk
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hle := X.r1s _ _ hmq
  have hmd := (anc0_of_child hq).trans (anc0_of_child hb)
  have hmk := hmd.trans (anc0_of_child hc)
  have above (g) (ha : Anc0 M g k) (hneq : g ≠ k) (hl' : entry M 1 g ≤ entry M 1 k) : Anc0 M g m :=
    anc0_par (anc0_par (anc0_par ha hneq hdk)
      (by intro h;subst g;omega) hqd) (by intro h;subst g;omega) hmq
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt ρ (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      exact anchor_le ha h X J ht hu hr hc
        (fun hh => by have := bump_e1 hh.2;omega)
        (above b ha.above ha.earlier.ne hb'.le) hmd hm
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk m
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm

theorem exit_le (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hg : Guard M i d) (hd : d ≠ i) (hc : k ∈ children M d)
    (hr : rk false k < rk true i) (hl : entry M 1 k ≤ entry M 1 i) : ρ.v k ≤ ρ.v i := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hdk := (mem_children_iff.mp hc).2
  have he := hg.rise hd
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne hdk
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hik := hg.1.trans (anc0_of_child hc)
  have above (g) (ha : Anc0 M g k) (hneq : g ≠ k) (hl' : entry M 1 g ≤ entry M 1 k) : Anc0 M g i := by
    have hgd := anc0_par ha hneq hdk
    rcases anc0_total hgd hg.1 with hh|hh
    · exact hh
    by_cases hgi : g = i
    · rw [hgi];exact .refl _
    have := (le1_window hg.2.2.1 hg.1).mp hg.2 g hh hgd hgi
    omega
  have hi := (h.rank _ h.size).1
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg'⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg'
    have hgi := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up ⟨by omega,by omega,.refl⟩ hg' hk)
    have hguard := (le1_window h.size hgi).mpr (fun t ht' ha' hc' => hw t ht' (ha'.trans hik) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hi
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt ρ (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg']
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      exact anchor_le ha h X J ht hu hr hc
        (fun hh => by have := bump_e1 hh.2;omega)
        (above b ha.above ha.earlier.ne hb'.le) hg.1 hi
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk i
      (above g ha hgk.ne h₁.le) hik (hg.1.le.trans_lt (mem_children hc).1).ne).2 hi

theorem narrow (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hq : q ∈ children M m) (h₁ : entry M 1 m < entry M 1 q) (h₂ : entry M 2 q = 1)
    (hr : rk false q < rk true i) : Narrow (ρ.v m) (ρ.v q) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  suffices ∀ n q, rk false q = n → q ∈ children M m →
      entry M 1 m < entry M 1 q → entry M 2 q = 1 →
      rk false q < rk true i → Narrow (ρ.v m) (ρ.v q) from this _ q rfl hq h₁ h₂ hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h₁ h₂ hr
    have hm := (mem_children hq).2
    have hp := par1_of_child (mem_children_iff.mp hq).2 h₁
    have h₃ : entry M 1 q ≠ 0 := by omega
    have h₄ : entry M 2 q ≠ 0 := by omega
    have hrm := (((h.rank q hm).2.2 h₃).1 _ hp).trans hr
    let F := bumpTerm M ρ q
    have hsum := isOT_sumN (one :: (children M q).map F) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · rfl
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
      exact h.bumps hm hr h₃ h₄ d hd)
    rw [(h.cons _ hm).2,vRhs,if_neg h₃,if_neg h₄,
      sf_ot (isOT_add (opt h hm hr) (isOT_omega hsum)),hp]
    have hl : lev (ρ.v m) ≤ ρ.v m := by
      by_cases hz : ρ.v m = z
      · rw [hz];exact le_rfl
      exact (lev_lt_of_ne_z hz).le
    apply add_narrow hl
    apply omega_narrow hsum
    apply sum_narrow (L:=[one]) (F:=F) (children_sorted M q)
    · intro t ht';rw [List.mem_singleton.mp ht'];exact ⟨rfl,z_le _⟩
    intro d hd
    refine ⟨h.bumps hm hr h₃ h₄ d hd,?_⟩
    unfold F bumpTerm
    split
    · rename_i hb
      have ho (k) (hk : k ∈ children M d) :=
        ((h.rank q hm).2.2 h₃).2.2 h₄ d hd hb k hk
      have hot (k) (hk : k ∈ children M d) := h.out k (mem_children hk).2 ((ho k hk).trans hr)
      have hv (k) (hk : k ∈ children M d) := (h.rank _ (mem_children hk).2).1.trans (ho k hk)
      have hc (k) (hk : k ∈ children M d) (hg : entry M 1 k < entry M 1 q) :
          lev (ρ.o k) ≤ ρ.v m := by
        obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children hk).2
        rw [hy,sf_ot (h.sub _ (mem_children hk).2 ((hv k hk).trans hr))]
        exact low h hs ht hrm hq hd hb hk ((hv k hk).trans hr) hg
      have hsum' := isOT_sumN ((children M d).map ρ.o) (by
        intro t ht'
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
        exact hot _ hk)
      constructor
      · apply omega_narrow hsum'
        apply sum_narrow (L:=[]) (F:=ρ.o) (children_sorted M d) (by simp)
        intro k hk
        refine ⟨hot k hk,?_⟩
        rcases lt_or_ge (entry M 1 k) (entry M 1 q) with hk'|hk'
        · exact ⟨.inl (hc k hk hk'),fun hl' => (hl'.not_ge (hc k hk hk')).elim⟩
        refine ⟨high h X hq h₁ hd hb hk ((hv k hk).trans hr) hk' ?_,
          fun _ => (X.loc.2.2.2 q d k hd hb hk hk').2.2.1⟩
        intro g hg hg₁ hg₂ hrg
        have hl' := hrg.trans (hv k hk)
        exact ih _ (hl'.trans_eq hn) g rfl hg hg₁ hg₂ (hl'.trans hr)
      intro hh
      by_contra hne
      apply hh.not_ge
      apply (lev_omega_le _).trans
      apply low_sum
      intro t ht'
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
      exact ⟨hot k hk,hc _ hk (lt_of_not_ge fun hh' => hne (X.loc.2.2.2 q d k hd hb hk hh').2.2.2)⟩
    exact ⟨.inl (z_le _),fun hl' => (T.not_lt_z _ hl').elim⟩

theorem right (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hj : j ∈ CL M i) (hu : upg M j = some (j+1)) (hx : x ∈ comps (ρ.v i) (ρ.v j)) : x = z := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨m,k,ha⟩ := anchor X hu
  have hp := (mem_children_iff.mp (cl_mem_children hj)).2
  have hmi := anc0_par ha.above ha.earlier.ne hp
  have hmi' := lt_of_lt_of_le (mem_children ha.left).1 hmi.le
  have hmi'' := (anc0_of_child ha.left).trans hmi
  have hmj := (mem_children (cl_mem_children hj)).2
  have hl := (le1_window hmj (anc0_of_par M 1 _ _ ha.par)).mp
    (le1_par1_up ⟨hmi'.trans h.size,hmi'.trans h.size,.refl⟩ ha.par hmj)
  have hg := (le1_window h.size hmi'').mpr
    (fun d hd he hn => hl d hd (he.trans (anc0_of_child (cl_mem_children hj))) hn)
  have hi := strict_guard h hg hmi'.ne' (h.rank _ h.size).1
  have h₁ := (upg_e12 hu).1
  have h₂ : entry M 2 j = 0 := by have := X.z2 j;have := (upg_e12 hu).2;omega
  have hr := (((h.rank j hmj).2.2 h₁).2.1 h₂ _ hu).trans (h.child hj).1
  have he := ha.eq.symm.trans ha.shape
  have h₃ : entry M 1 m < entry M 1 (j+1) := by rw [e1_of_col he];exact par1_entry_lt ha.par
  have h₄ : entry M 2 (j+1) = 1 := by have := X.z2 (j+1);have := e2_of_col he;omega
  rw [upgraded h hmj (h.child hj).1 h₁ h₂ hu] at hx
  exact narrow_comps (h.sub _ (mem_children ha.right).2 hr)
    (narrow h hs ht ha.right h₃ h₄ hr) hi hx

theorem risk_row (h : Ready M (valuation M) rk i) (hs : standard M) (ht : LocalOrder M (valuation M) rk i)
    {A : List Nat} (hr : Risk M p i A j x y) (hx : InIndex M p i j x) :
    entry M 1 i < entry M 1 j ∧ entry M 2 j = 1 ∧ upg M j = none := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have hu : upg M j = none := by
    cases hg : upg M j with
    | none => rfl
    | some k =>
      have he := upward h hs hj hr.raised hg
      subst k
      exact (hr.large.not_ge (by rw [right h hs ht hj hg hx.2.2.2.2];exact z_le _)).elim
  have h₂ := hx.2.2.2.1.resolve_right (fun hn => hn hu)
  exact ⟨row_two hs hj h₂,by have := (sInvXJ_std hs.1 hs.2).1.z2 j;omega,hu⟩

theorem returns (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hj : j ∈ children M i) (h₁ : entry M 1 i < entry M 1 j) (h₂ : entry M 2 j = 1)
    (hr : rk false j < rk true i) (hb : Below (ρ.v j) b)
    (hx : Excess (ρ.v i) b (ρ.v j)) : ∃ q d k, ReturnAt M ρ rk i j q d k b := by
  have X := (sInvXJ_std hs.1 hs.2).1
  suffices ∀ n q, rk false q = n → q ∈ children M i → entry M 1 i < entry M 1 q →
      entry M 2 q = 1 → j ≤ q → rk false q ≤ rk false j →
      Excess (ρ.v i) b (ρ.v q) → ∃ q d k, ReturnAt M ρ rk i j q d k b from
    this _ j rfl hj h₁ h₂ le_rfl le_rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h₃ h₄ hjq hl hex
    have hv : ρ.v q ≤ ρ.v j := by
      rcases lt_or_eq_of_le hjq with hh|rfl
      · exact ht hj hq hh h₃ h₄ hr (hl.trans_lt hr)
      exact le_rfl
    have hrq := hl.trans_lt hr
    obtain ⟨d,k,hd,he,hk,hrk,hx'⟩ := from_grand h hq h₃ h₄ hrq (hb.down hv) hex
    rcases lt_or_ge (entry M 1 k) (entry M 1 q) with hlt|hge
    · have hm := (mem_children hk).2
      have hr' := hrk.trans hrq
      have hw := low h hs ht (h.rank _ h.size).1 hq hd he hk ((h.rank _ hm).1.trans hr') hlt
      obtain ⟨hv',hcmp⟩ := excess_output h hm hr' hw hx'
      exact ⟨q,d,k,hq,hjq,h₃,h₄,hl,hd,he,hk,hlt,hrk,hv',hcmp⟩
    obtain ⟨_,hg,hg₁,hg₂,hg',hx''⟩ := relay h X hq h₃ hd he hk hge hrk hrq
      ((z_le _).trans_lt hb.whole) hx'
    have := (mem_children hd).1
    have := (mem_children hk).1
    exact ih _ (hg'.trans_eq hn) (k+1) rfl hg hg₁ hg₂ (by omega) (hg'.le.trans hl) hx''

theorem on_exit (h : Ready M ρ rk i) (hs : standard M) (ht : LocalOrder M ρ rk i)
    (hj : j ∈ children M i) (hd : Branch M i j d) (hk : k ∈ children M d)
    (hr : rk true k < rk true i) (hl : entry M 1 k ≤ entry M 1 i)
    (hh : Hidden (ρ.v i) s b (ρ.o k)) : Back M ρ rk i j b := by
  have hm := (mem_children hk).2
  have hdi := ((mem_children hj).1.trans_le hd.under.le).ne'
  have hv := exit_le h hs ht hd.guard hdi hk ((h.rank _ hm).1.trans hr) hl
  exact ⟨d,k,⟨hd.guard,hk,hl,j,hj,le_rfl,hd.under,fun h => (h rfl).elim⟩,
    hr,excess_output h hm hr hv hh.excess⟩

structure Run (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat) (i j : Nat) (b : T) : Prop where
  ready : Ready M ρ rk i
  std : standard M
  twins : LocalOrder M ρ rk i
  prev : Earlier M ρ rk i
  child : j ∈ children M i
  leftRank : rk false j < rk true i
  rise : entry M 1 i < entry M 1 j
  ceiling : Ceiling (ρ.v j) b

namespace Run
variable (R : Run M ρ rk i j b)
include R

theorem side (hq : q ∈ children M i) (hjq : j ≤ q)
    (h₁ : entry M 1 i < entry M 1 q) (h₂ : entry M 2 q = 1)
    (hr : rk false q < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.v q)) :
    Back M ρ rk i j b := by
  have X := (sInvXJ_std R.std.1 R.std.2).1
  have hv : ρ.v q ≤ ρ.v j := by
    rcases lt_or_eq_of_le hjq with hl|rfl
    · exact R.twins R.child hq hl h₁ h₂ R.leftRank hr
    exact le_rfl
  have hl := hv.trans_lt (lt_Om_self _)
  have hb : Below (ρ.v q) b := ⟨hl.trans_le R.ceiling.whole,
    fun t ht => hl.trans_le (R.ceiling.each t ht)⟩
  obtain ⟨q',d,k,hk⟩ := returns R.ready R.std R.twins hq h₁ h₂ hr hb hx.excess
  have hg' := (branch_start hk.sibling hk.raised).guard
  refine ⟨d,k,⟨hg'.down hk.bumpChild (by rw [bump_e1 hk.shape];exact hk.raised),hk.grand,
    ?_,q',hk.sibling,hjq.trans hk.after,anc0_of_child hk.bumpChild,fun _ => ⟨hk.shape,hk.bumpChild⟩⟩,
    hk.early.trans (hk.old.trans_lt hr),hk.same,hk.cmp⟩
  have := X.r1s _ _ (mem_children_iff.mp hk.sibling).2
  have := hk.small
  omega

theorem step (ih : Trace M ρ rk i j b n) (hd : Branch M i j d) (hk : k ∈ children M d)
    (he : d = j → col M k ≠ bump M j) (hr : rk true k < n) (hl : rk true k < rk true i)
    (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.o k)) : Back M ρ rk i j b := by
  rcases lt_or_ge (entry M 1 i) (entry M 1 k) with hw|hw
  · exact ih true k (hd.child hk he hw) hr hl hx
  exact on_exit R.ready R.std R.twins R.child hd hk hl hw hx

theorem out (ih : Trace M ρ rk i j b (rk true k)) (hk : Branch M i j k)
    (hr : rk true k < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.o k)) :
    Back M ρ rk i j b := by
  have h := R.ready
  have hm := hk.guard.2.2.1
  obtain ⟨ho,hs⟩ := output h R.prev hm hr
  have hl := (h.rank _ hm).1
  rw [ho,Hidden] at hx
  rcases hx with ⟨_,hv,hb⟩|⟨ha,hx|hx⟩|hx
  · by_cases hn : CL M k = []
    · rw [hn] at hb
      exact ((z_lt_psi _ _ _).trans_le R.ceiling.whole).not_ge hb |>.elim
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨X,J⟩ := sInvXJ_std R.std.1 R.std.2
    exact (hv.not_ge (hk.floor X R.child R.rise h J (hl.trans hr) ⟨d,cl_mem_children hd⟩)).elim
  · exact ih false k hk hl (hl.trans hr) hx
  · obtain ⟨d,hd,hx⟩ := hidden_list ha hs (R.prev k hm hr) hx
    have hc : Counted M k d := of_decide_eq_true (List.mem_filter.mp hd).2
    have hv := (h.rank k hm).2.1 d (cl_mem_children hd) hc.1 hc.2
    exact R.step ih hk (cl_mem_children hd) (by rintro rfl;exact hc.1) hv (hv.trans hr) hx
  exact False.elim hx

theorem index (ih : Trace M ρ rk i j b (rk false k)) (hk : Branch M i j k)
    (hr : rk false k < rk true i) (hx : Hidden (ρ.v i) (ρ.v j) b (ρ.v k)) :
    Back M ρ rk i j b := by
  have h := R.ready
  have X := (sInvXJ_std R.std.1 R.std.2).1
  have I := X.toSInv
  have hm := hk.guard.2.2.1
  have he := hk.rise R.child
  have h₁ : entry M 1 k ≠ 0 := by omega
  have rank := (h.rank k hm).2.2 h₁
  rcases hidden_index h R.ceiling hm hr hx with ⟨m,hp,hg⟩|⟨q,hu,hg⟩|⟨d,g,hd,hb,hh,hg⟩
  · rcases hk.parent R.child hp with rfl|hm'
    · obtain ⟨x,hx,_⟩ := hg.excess
      rw [comps_nil_of_le (h.sub _ h.size (h.rank _ h.size).1) le_rfl] at hx
      contradiction
    exact ih false m hm' (rank.1 _ hp) ((rank.1 _ hp).trans hr) hg
  · obtain ⟨m,hp,hq,heq,hh⟩ := upg_facts hu
    have hq' := mem_children_iff.mpr ⟨upg_lt hm hu,hq⟩
    have h₂ : entry M 2 k = 0 := by have := X.z2 k;have := (upg_e12 hu).2;omega
    have hl := rank.2.1 h₂ q hu
    have h₃ : entry M 1 i < entry M 1 q := by omega
    rcases hk.parent R.child hp with hmi|hm'
    · subst m
      have hv : entry M 2 q = 1 := by
        obtain ⟨_,_,_,hcol,_⟩ := upg_spec hu
        have := e2_of_col hcol;have := X.z2 q;omega
      have hjq : j ≤ q := by
        rcases hh with hh|⟨ha,hlt⟩
        · have := hk.under.le;omega
        rcases anc0_total hk.under ha with hqj|hqj
        · exact hqj.le
        by_cases he' : q = j
        · rw [he']
        have := (anc0_par hqj he' (mem_children_iff.mp R.child).2).le
        have := (mem_children hq').1;omega
      exact R.side hq' hjq h₃ hv (hl.trans hr) hg
    have hn : m = j → col M q ≠ bump M j := by
      intro h he'
      subst m
      have := par1_entry_lt hp
      have := bump_e1 he'
      omega
    exact ih false q (hm'.child hq' hn h₃) hl (hl.trans hr) hg
  have h₂ := I.bumpE2 k d hd hb
  by_cases he' : k = j
  · subst k;exact R.side R.child le_rfl R.rise h₂ hr hx
  have hd' := hk.child hd (fun h => (he' h).elim) (by rw [bump_e1 hb];exact he)
  have hl := rank.2.2 (by omega) d hd hb g hh
  have hjd := hk.under.le.trans_lt (mem_children hd).1
  exact R.step ih hd' hh (by intro h;omega) hl (hl.trans hr) hg

theorem trace : Trace M ρ rk i j b (rk true i) := by
  suffices ∀ n, Trace M ρ rk i j b n from this _
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f k hk hl hr hx
    cases f
    · exact R.index (ih _ hl) hk hr hx
    exact R.out (ih _ hl) hk hr hx

end Run

section
variable {A : List Nat} (H : Data M p) (h : Ready M (valuation M) rk i)
include H h

theorem index_return (ht : LocalOrder M (valuation M) rk i) (hr : Risk M p i A j x y) (hx : InIndex M p i j x) :
    ∃ q d k, ReturnAt M (valuation M) rk i j q d k (LimitAt (valuation M) i A j y) ∧
      psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z < (valuation M).o k := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨h₁,h₂,_⟩ := risk_row h H.std ht hr hx
  have hl := (h.child hj).1
  obtain ⟨q,d,k,hk⟩ := returns h H.std ht (cl_mem_children hj) h₁ h₂ hl
    (hr.below h) ⟨x,hx.2.2.2.2,hr.large.le⟩
  refine ⟨q,d,k,hk,lt_of_le_of_ne hk.cmp ?_⟩
  intro hh
  apply hr.invalid H h (.inl hx)
  rw [hh]
  exact h.out _ (mem_children hk.grand).2 (hk.early.trans (hk.old.trans_lt hl))

variable (hh : Earlier M (valuation M) rk i) (ht : LocalOrder M (valuation M) rk i)
include hh ht

theorem argument_back (hr : Risk M p i A j x y) (hx : InArgument M p i j x y) :
    Back M (valuation M) rk i j (LimitAt (valuation M) i A j y) := by
  obtain ⟨C,he⟩ := hr.frame.pos
  have hj : j ∈ CL M i := by simp [he]
  have ho := (h.child hj).2.2
  rw [hr.output] at ho
  have ha := hidden_of hr.large.le (isOT_arg ho) hx.2.2.1 hx.2.2.2.1
  have hn : CL M j ≠ [] := by
    intro hn
    rw [leaf_y h hj hr.output hn] at ha
    exact ha
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hm := cl_mem_children hj
  have hl := (h.rank i h.size).2.1 j hm hc.1 hc.2
  have h₁ := start h H.std hj hr.raised hn
  have hs := (before_step h he hr.frame.order hr.output).2
  have R : Run M (valuation M) rk i j (LimitAt (valuation M) i A j y) :=
    ⟨h,H.std,ht,hh,hm,(h.child hj).1,h₁,(z_le _).trans_lt hr.raised,om_le_step ho hs,
      fun t ht => (psi_le_psi_arg (z_le _)).trans (step_summands_ge ho hs t ht)⟩
  apply R.trace true j (branch_start hm h₁) hl hl
  change Hidden _ _ _ ((valuation M).o j)
  rw [hr.output,Hidden]
  exact .inr (.inl ⟨hr.raised.le,.inr ha⟩)

theorem both (hr : Risk M p i A j x y) (hx : InIndex M p i j x ∨ InArgument M p i j x y) :
    ∃ d k, Reentry M i j d k ∧ rk true k < rk true i ∧ (valuation M).v k = (valuation M).v i ∧
      psi ((valuation M).v i) (LimitAt (valuation M) i A j y) z < (valuation M).o k := by
  have hb : Back M (valuation M) rk i j (LimitAt (valuation M) i A j y) := by
    rcases hx with hx|hx
    · obtain ⟨q,d,k,hk,_⟩ := index_return H h ht hr hx
      obtain ⟨C,he⟩ := hr.frame.pos
      have hj : j ∈ CL M i := by simp [he]
      exact hk.back (sInvXJ_std H.std.1 H.std.2).1 (h.child hj).1
    exact argument_back H h hh ht hr hx
  obtain ⟨d,k,hk,hl,hv,hc⟩ := hb
  refine ⟨d,k,hk,hl,hv,lt_of_le_of_ne hc ?_⟩
  intro he
  apply hr.invalid H h hx
  rw [he];exact h.out _ (mem_children hk.2.1).2 hl

end

theorem clear_of_returns (H : Data M p) (h : Ready M (valuation M) rk i) (hh : Earlier M (valuation M) rk i)
    (ht : LocalOrder M (valuation M) rk i) (hb : ReturnBound M p i rk) : Clear M p i := by
  intro A j x y hr hx
  obtain ⟨d,k,hk,hl,hv,hlt⟩ := both H h hh ht hr hx
  obtain ⟨C,he,hc,_⟩ := hr.suffix
  exact hlt.not_ge (hb A j y ⟨C,he,hc⟩ hr.old hr.increased hr.raised hr.output d k hk hl hv)

/-! ## Only the right value needs an upper bound from outside the induction -/

/-- A crossing can only occur when the right subscript increased strictly.
Its entire dependency tree has already been evaluated. -/
def Rise (M : Mat) (p : Nat) (rk : Bool → Nat → Nat) (n : Nat) :=
  ∀ i d j, Neighbors M i d j → j < p → rk false j < rk true n →
    ChgX M p false j → topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation (M.take p)).v j < (valuation M).v j →
    (valuation M).v j ≤ (valuation (M.take p)).v d

theorem right_bound (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (test : Rise M p rk n)
    (h : Neighbors M i d j) (hr : rk false j < rk true n) :
    (valuation M).v j ≤ (valuation (M.take p)).v d := by
  by_contra! hh
  obtain ⟨hj,hn⟩ := crossing H hv h hh
  have h' := h.old hj
  have hg := (ht i d j h'.left h'.right h'.lt h'.next h'.same h'.above h'.last).trans_lt hh
  have hc : ChgX M p false j := by
    by_contra he
    exact hg.ne ((H.agree hj).2 he).symm
  have I := H.inv
  have top := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hj
  exact hh.not_ge (test _ _ _ h hj hr hc top.1 hn hg)

/-- The entire interval up to the immediate predecessor is handled by
the shorter matrix. Only its two outer calls need rank bounds. -/
theorem local_order (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (test : Rise M p rk n)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n) :
    LocalOrder M (valuation M) rk n := by
  intro i d j hd hj hdj h₁ h₂ hl hr
  let L := (children M i).filter (fun e => decide (e < j))
  have hm : d ∈ L := List.mem_filter.mpr ⟨hd,decide_eq_true hdj⟩
  obtain ⟨A,k,hk⟩ := (AT0.nil_or_snoc L).resolve_left (List.ne_nil_of_mem hm)
  have hs : L.Pairwise (· < ·) := (children_sorted M i).filter _
  have hkl : k ∈ L := by simp [hk]
  have hkm := (List.mem_filter.mp hkl).1
  have hkj : k < j := of_decide_eq_true (List.mem_filter.mp hkl).2
  have last (e) (he : e ∈ L) : e ≤ k := by
    rw [hk] at hs he
    rcases List.mem_append.mp he with hm|hm
    · exact ((List.pairwise_append.mp hs).2.2 _ hm k (by simp)).le
    exact (List.mem_singleton.mp hm).le
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have he := t_child_col X (mem_children_iff.mp hj).2 (mem_children hj).2 h₂ h₁ hkm hkj.le
  have bound := right_bound H hv ht test (i:=i) (d:=k) (j:=j)
    ⟨hkm,hj,hkj,fun e he' he'' => le_of_not_gt (fun h' =>
      he''.not_ge (last e (List.mem_filter.mpr ⟨he',decide_eq_true h'⟩))),he,h₁,h₂⟩ hr
  have := H.len
  have := (mem_children hj).2
  apply le_trans _ ((grow H h hh (by omega : d < p)).2 hl)
  apply bound.trans
  rcases (last d hm).eq_or_lt with rfl|hdk
  · exact le_rfl
  have hT := Sibling.take (i:=p) H.std
  have hi := (mem_children hd).1
  have hkm' : k ∈ children (M.take p) i := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨hkm,decide_eq_true (by omega)⟩
  have hd' : d ∈ children (M.take p) i := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨hd,decide_eq_true (by omega)⟩
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
  apply twins_le (sInvXJ_std hT.1 hT.2).1 ht hd' hkm' hdk
  · rw [entry_take _ _ (by omega),entry_take _ _ (by omega),he.2.1]
    exact h₁
  · rw [entry_take _ _ (by omega),he.2.2,h₂]


def Checks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i →
    Rise M p rk i ∧ HardTies M p i ∧ HardReturns M p i rk

theorem establish (checks : Checks) (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (h : Ready M (valuation M) rk i) :
    Holds M (valuation M) i := by
  suffices ∀ n j, rk true j = n → Ready M (valuation M) rk j → Holds M (valuation M) j from
    this _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj h'
    have hh : Earlier M (valuation M) rk j := by
      intro d hd hl
      exact (ih _ (hl.trans_eq hj) d rfl ⟨h'.cons,h'.rank,hd,
        fun e he hlt => h'.sub e he (hlt.trans hl),fun e he hlt => h'.out e he (hlt.trans hl)⟩).1
    obtain ⟨rise,hp,hb⟩ := checks M p H hv ht rk j h' hh
    have tw : LocalOrder M (valuation M) rk j := local_order H hv ht rise h' hh
    have eq := ties_of_other H hv (ties_of_obstacles h' hh hp)
    have bnd := bound_of_prefix H hv h' hh (returns_of_obstacles H h' hh hb)
    exact holds H h' (hv _ (by have := H.len;omega)) hh (pairs H h' hh tw eq)
      (clear_of_returns H h' hh tw bnd)

/-- Recover all sibling comparisons after proving regularity. At this
point the call on the right can itself serve as the induction root. -/
theorem finish (checks : Checks) (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (v : Valid M) :
    Twins M (valuation M) := by
  intro i d j hd hj hdj hnext he ha hb
  obtain ⟨r,hr⟩ := rk_std H.std.1 H.std.2
  have hl := (mem_children hj).2
  have h : Ready M (valuation M) r j := ⟨consistent H.std.1 H.std.2,hr,hl,
    fun e hx _ => v.1.1.ot_v e hx,fun e hx _ => v.1.1.ot_o e hx⟩
  have hh : Earlier M (valuation M) r j := fun e _ _ => (v.2 e).1
  have b := right_bound H hv ht (checks M p H hv ht r j h hh).1
    (i:=i) (d:=d) (j:=j) ⟨hd,hj,hdj,hnext,he,ha,hb⟩ (hr _ hl).1
  have := H.len
  have growAll := (Truncation.erase H.std H.len v.1.1 H.pre.ot_o).2
  exact b.trans (growAll d (by omega)).2

theorem valid_twins (checks : Checks) (hs : standard M) :
    Valid M ∧ Twins M (valuation M) := by
  suffices ∀ n N, standard N → N.length = n → Valid N ∧ Twins N (valuation N) from this _ _ hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN hn
    have prev (l) (hl : l < N.length) :=
      ih l (by omega) (N.take l) (Sibling.take hN) (by rw [List.length_take];omega)
    have hv : Prior N := fun l hl => (prev l hl).1
    cases n with
    | zero =>
      refine ⟨⟨⟨⟨fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩,
        fun i hi => by omega⟩,fun i => outside (by omega)⟩,?_⟩
      intro i d j hd
      have := (mem_children hd).2
      omega
    | succ p =>
      have H : Data N p := ⟨hN,hn.symm,(hv p (by omega)).1.1⟩
      have old := (prev p (by omega)).2
      obtain ⟨r,hr⟩ := rk_std hN.1 hN.2
      have hc := consistent hN.1 hN.2
      have hg := ready_induction hc hr (fun _ h => parent h (establish checks H hv old h))
      have v : Valid N := by
        refine ⟨hg,fun j => ?_⟩
        by_cases hj : j < N.length
        · exact establish checks H hv old (rk:=r) ⟨hc,hr,hj,
            fun d hd _ => hg.1.ot_v _ hd,fun d hd _ => hg.1.ot_o _ hd⟩
        exact outside hj
      exact ⟨v,finish checks H hv old v⟩

theorem complete (checks : Checks) : Complete :=
  Vault.Sweep.complete_of_order (fun _ hs => (valid_twins checks hs).2)
    (fun _ hs => (valid_twins checks hs).1.1.1)

#print axioms spine_rank
#print axioms local_order
#print axioms pairs
#print axioms clear_of_returns
#print axioms valid_twins
#print axioms complete

end Ytosk.Inverse.Extension.Walk.Ranked
