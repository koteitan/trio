import Inverse.VaultReturnCut

/-! # Transport of subscripts across a first differing column

Immediately before the different column a forward upgrade on the
right becomes an ancestor upgrade on the left. The earlier sibling
is an ancestor of the final common column. A strict increase of depth
on the left makes this ancestor eligible.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem bump_of_topped (hs : standard M) (hc : c ∈ children M b) (ht : topped M b = true) :
    col M c = bump M b := by
  have X := (sInvXJ_std hs.1 hs.2).1
  unfold topped at ht
  cases hh : (children M b).getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hh] at hc
    contradiction
  | some e =>
    rw [hh] at ht
    have he : col M e = bump M b := of_decide_eq_true ht
    have h₂ := X.loc.2.2.1 _ _ (List.mem_of_getLast? hh) he
    obtain ⟨K,hK⟩ := List.getLast?_eq_some_iff.mp hh
    exact all_bump_of_last X.r0p X.z2 X.loc.1 X.loc.2.1 h₂ hK he _ hc

theorem frozen (hs : standard M) (hv : Prior M) (hb : b < u) (hu : u ≤ M.length)
    (hn : topped (M.take u) b ≠ true) :
    (valuation (M.take u)).v b = (valuation M).v b := by
  obtain ⟨c,hc,he⟩ : ∃ c ∈ children (M.take u) b, col (M.take u) c ≠ bump (M.take u) b := by
    unfold topped at hn
    cases hh : (children (M.take u) b).getLast? with
    | none => rw [hh] at hn;exact (hn rfl).elim
    | some c =>
      rw [hh] at hn
      exact ⟨_,List.mem_of_getLast? hh,fun he => hn (decide_eq_true he)⟩
  rw [children_take,List.mem_filter] at hc
  have hcu : c < u := of_decide_eq_true hc.2
  rw [col_take _ hcu,bump_take _ hb] at he
  suffices ∀ n, u ≤ n → n ≤ M.length → (valuation (M.take u)).v b = (valuation (M.take n)).v b by
    simpa using this _ hu le_rfl
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hn ih =>
    intro hlen
    have ht : (M.take (n+1)).take n = M.take n := by rw [List.take_take,min_eq_left (by omega)]
    have H : Data (M.take (n+1)) n :=
      ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
    have ha : ¬ ChgX (M.take (n+1)) n false b := by
      intro ha
      have I := H.inv
      have hh := ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab ha).1 rfl (by omega)).1
      rw [ht] at hh
      have hc' : c ∈ children (M.take n) b := by
        rw [children_take,List.mem_filter]
        exact ⟨hc.1,decide_eq_true (by omega)⟩
      have he' := bump_of_topped (Sibling.take hs) hc' hh
      rw [col_take M (by omega : c < n),bump_take M (by omega : b < n)] at he'
      contradiction
    rw [(H.agree (by omega : b < n)).2 ha,ht]
    exact ih (by omega)

theorem Gap.insert (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (ht : 0 < t) : Insert (M.take (d+t)) (M.take (j+t)) d (j-d) := by
  have hdj := g.before
  have hl := g.size
  have len : (M.take (j+t)).length = j+t := by rw [List.length_take];omega
  have h₁ : d ∈ children (M.take (j+t)) i := by
    rw [children_take,List.mem_filter]
    exact ⟨hd,decide_eq_true (by omega)⟩
  have h₂ : j ∈ children (M.take (j+t)) i := by
    rw [children_take,List.mem_filter]
    exact ⟨hj,decide_eq_true (by omega)⟩
  have he : EqBlock (M.take (j+t)) d j ((M.take (j+t)).length-j) := by
    rw [len]
    intro a ha
    rw [col_take M (by omega : d+a < j+t),col_take M (by omega : j+a < j+t)]
    exact g.same _ (by omega)
  have ins := overlap_insert h₁ h₂ hdj he
  rwa [len,show j+t-j = t by omega,List.take_take,min_eq_left (by omega)] at ins


/-- Trace a target on the common ancestor chain back through the
insertion. Its column and both row-one parent references correspond. -/
theorem pull (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (ht : 0 < t)
    (h₁ : entry M 1 y ≠ 0) (h₂ : entry M 2 y = 0)
    (hp : par M 1 y = some m) (hq : par M 1 b = some m)
    (he : col M b = (entry M 0 m + 1,entry M 1 y,entry M 2 m + 1))
    (ha : Anc0 M b y) (hb : b < y) (hn : entry M 0 b < entry M 0 (x+1)) :
    ∃ a, shk d (j-d) a = b ∧ a < x ∧ upg M x = some a := by
  have ins := g.insert hd hj ht
  have hsize := g.size
  have hdj := g.before
  have hl : (M.take (d+t)).length = d+t := by rw [List.length_take];omega
  have hxl : x < (M.take (d+t)).length := by omega
  have hxy : shk d (j-d) x = y := by rw [shk,if_pos (by omega)];omega
  have hab : Anc0 (M.take (j+t)) b y :=
    (anc0_congr_le (B:=y) (fun _ h => par_take M 0 _ (by omega : _ < j+t)) le_rfl).mpr ha
  have hm := mem_ancL_of_anc hab hb.ne
  rw [← hxy,ins.chain hxl] at hm
  obtain ⟨a,ham,heq⟩ := List.mem_map.mp hm
  have hax := mem_ancL_lt ham
  have hanc : Anc0 M a x :=
    (anc0_congr_le (B:=x) (fun _ h => par_take M 0 _ (by omega : _ < d+t)) le_rfl).mp
      (anc0_of_mem_ancL ham)
  have hp' := ins.weak hxl
  rw [hxy,par_take M 1 _ (by omega : y < j+t),hp,par_take M 1 _ (by omega : x < d+t)] at hp'
  cases hp₀ : par M 1 x with
  | none => rw [hp₀] at hp';contradiction
  | some r =>
    rw [hp₀,Option.map_some] at hp'
    have hr := Option.some.inj hp'
    subst m
    have hrx := par_lt _ _ _ _ hp₀
    have hq' := ins.weak (by omega : a < (M.take (d+t)).length)
    rw [heq,par_take M 1 _ (by omega : b < j+t),hq,par_take M 1 _ (by omega : a < d+t)] at hq'
    have har : par M 1 a = some r :=
      (option_map_inj (shk_inj d (j-d))).mp hq'.symm
    have eq := ins.cols _ (by omega : a < (M.take (d+t)).length)
    rw [heq,col_take M (by omega : b < j+t),col_take M (by omega : a < d+t)] at eq
    have hrb := par_lt _ _ _ _ hq
    have er := ins.rows (by omega : r < (M.take (d+t)).length)
    simp only [entry_take M _ (by omega : shk d (j-d) r < j+t),
      entry_take M _ (by omega : r < d+t)] at er
    have ey := ins.rows hxl
    simp only [hxy,entry_take M _ (by omega : y < j+t),entry_take M _ (by omega : x < d+t)] at ey
    have := e0_of_col he
    rw [er.1,ey.2.1,er.2.2] at he
    rw [ey.2.1] at h₁
    rw [ey.2.2] at h₂
    exact ⟨a,heq,hax,upg_of_anc_target (by omega) h₁ h₂ hp₀ har
      (eq.symm.trans he) hanc hax.ne (by omega)⟩

theorem target_open (hs : standard M) (hax : a < x) (hu : upg M x = some a) :
    topped (M.take (x+1)) a ≠ true := by
  obtain ⟨_,_,_,_,h|⟨ha,_⟩⟩ := upg_spec hu
  · omega
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨c,hc,hcx⟩ := child_toward ha hax.ne (by have := upg_succ_lt hu;omega)
  have := hcx.le
  have hm : c ∈ children (M.take (x+1)) a := by
    rw [children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true (by omega)⟩
  intro h
  have he := bump_of_topped (Sibling.take hs) hm h
  rw [col_take M (by omega : c < x+1),bump_take M (by omega : a < x+1)] at he
  exact X.toSInv.uab _ _ hu (by omega) _ hc he hcx

theorem jump_value (hs : standard M) (hv : Prior M) (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (ht : 0 < t)
    (hx : x+1 = d+t) (hab : shk d (j-d) a = b) (hax : a < x) (hu : upg M x = some a) :
    (valuation (M.take (d+t+1))).v x = (valuation M).v b := by
  have hdj := g.before
  have hl := g.size
  have hu' : upg (M.take (d+t+1)) x = some a := (upg_take M (by omega : x+1 < d+t+1)).trans hu
  have hts := Sibling.take (i:=d+t+1) hs
  have hgood := (hv (d+t+1) (by omega)).1.1
  have hxl : x < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have h₂ : entry (M.take (d+t+1)) 2 x = 0 := by
    rw [entry_take M 2 (by omega : x < d+t+1)]
    have := (upg_e12 hu).2
    have := (sInvXJ_std hs.1 hs.2).1.z2 x
    omega
  refine (v_upg_eq (consistent hts.1 hts.2) hxl (upg_e12 hu').1 h₂ hu'
    (vOpt_ot hgood hxl) (fun _ _ _ _ hm => hgood.ot_o _ (mem_children hm).2)).trans ?_
  have hna := target_open hs hax hu
  rw [hx] at hna
  refine (read_prefix hs hv (by omega : x < d+t+1) hax (by omega) (.inr hu')).trans ?_
  by_cases hda : d ≤ a
  · have ha : a < (M.take (d+t)).length := by rw [List.length_take];omega
    have he := (g.insert hd hj ht).top hda ha
    rw [hab] at he
    rw [shk,if_pos hda] at hab
    refine (frozen hs hv (by omega : a < d+t) (by omega) hna).symm.trans
      (Eq.trans ?_ (frozen hs hv (by omega : b < j+t) (by omega) (he ▸ hna)))
    have val := (synced hs hv hd hj g t le_rfl (a-d) (by omega)).2
    rw [show d+(a-d) = a by omega,show j+(a-d) = b by omega] at val
    exact val
  rw [shk,if_neg hda] at hab
  rw [hab]


theorem fixed_step (H : Data M p) (hu : u ≤ p) (hb : b < u)
    (hn : topped (M.take u) b ≠ true) : (valuation M).v b = (valuation (M.take p)).v b := by
  apply (H.agree (hb.trans_le hu)).2
  intro hc
  have I := H.inv
  have hp := ((chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl
    (hb.trans_le hu)).1
  apply hn
  unfold topped
  cases hh : (children (M.take u) b).getLast? with
  | none => rfl
  | some c =>
    have hm := List.mem_of_getLast? hh
    rw [children_take,List.mem_filter] at hm
    have hc' : c < u := of_decide_eq_true hm.2
    have hc'' : c ∈ children (M.take p) b := by
      rw [children_take,List.mem_filter]
      exact ⟨hm.1,decide_eq_true (by omega)⟩
    have he := bump_of_topped (Sibling.take H.std) hc'' hp
    rw [col_take M (by omega : c < p),bump_take M (by omega : b < p)] at he
    apply decide_eq_true
    rw [col_take M hc',bump_take M hb,he]

theorem deeper (hs : standard M) (g : Gap M d j t) (hd : d ∈ children M i)
    (hj : j ∈ children M i) (ht : 0 < t) (hx : x+1 = d+t) (hy : y+1 = j+t)
    (hc : Anchor M y m c) : entry M 0 c < entry M 0 (x+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have he := hc.eq
  have hlt := g.drop
  rw [← hx,← hy,← he] at hlt
  have hdj := g.before
  have hl := g.size
  have h₀ : entry M 0 d = entry M 0 j := by
    rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2]
  have floor : ∀ u, u ≤ t → entry M 0 d ≤ entry M 0 (d+u) := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu
      rcases lt_or_ge (d+u) j with h|h
      · have := (mem_children hd).1
        have := ((par0_spec M).mp (mem_children_iff.mp hj).2).2.2 (d+u) (by omega) h
        omega
      have hl := ih (d+u-j) (by omega) (by omega)
      rw [g.same.e0 (t:=d+u-j) (by omega),show j+(d+u-j) = d+u by omega] at hl
      exact hl
  by_cases hcj : c < j
  · have hcy := hc.earlier
    have hh : entry M 0 c < entry M 0 j := by
      exact anc0_e0_lt (anc_between hc.above j hcj.le (by omega)) hcj.ne
    have := floor t le_rfl
    rw [hx]
    omega
  have hcy := hc.earlier
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hcj)
  have heq := g.same r (by omega)
  have hcol := g.same.e0 (t:=r) (by omega)
  by_contra! hn
  have hh : entry M 0 (x+1) = entry M 0 (d+r) := by
    unfold colLtB at hlt
    have hh := of_decide_eq_true hlt
    rw [entry_col M (j+r),entry_col M (x+1)] at hh
    simp only at hh
    omega
  have hpar : ∃ a, par M 0 (d+r) = some a := by
    have := X.r0p _ _ (mem_children_iff.mp hd).2
    have := floor r (by omega)
    exact par0_some_of (M:=M) (by have := (mem_children hd).1;omega : 0 < d+r) (by rw [X.e00];omega)
  obtain ⟨a,hp⟩ := hpar
  have hw (v) (ha : d+r < v) (hv : v < x+1) : entry M 0 (d+r) < entry M 0 v := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ v by omega)
    rw [g.same.e0 (t:=w) (by omega),hcol]
    exact anc0_interval hc.above _ (by omega) (by omega)
  obtain ⟨ha,ha',hb⟩ := (par0_spec M).mp hp
  have hnext : par M 0 (x+1) = some a := by
    refine (par0_spec M).mpr ⟨by omega,by omega,?_⟩
    intro v hv hv'
    rcases lt_trichotomy v (d+r) with h|h|h
    · have := hb v hv h;omega
    · rw [h,hh]
    have := hw v h hv'
    omega
  have le := AQS.sib_colLe X.loc.1
    (mem_children_iff.mpr ⟨by omega,hp⟩) (mem_children_iff.mpr ⟨by omega,hnext⟩) (by omega)
  rw [heq] at le
  unfold colLe at le
  unfold colLtB at hlt
  have := of_decide_eq_true hlt
  omega

theorem at_jump (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (ht : 0 < t)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hr : rk false y < rk true n)
    (prev : Before M p rk (rk false y)) (hu : upg M y = some b) :
    (valuation M).v y ≤ (valuation (M.take (d+t+1))).v x := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hl := g.size
  have lt := g.drop
  rw [← hx,← hy, entry_col M (y+1),entry_col M (x+1)] at lt
  unfold colLtB at lt
  simp only [decide_eq_true_eq] at lt
  have h₁ := (upg_e12 hu).1
  have h₂ : entry M 2 y = 0 := by have := X.z2 y;have := (upg_e12 hu).2;omega
  have hyl : y < M.length := by omega
  rw [upgraded h hyl hr h₁ h₂ hu]
  obtain ⟨m,hp,hq,he,heq|⟨ha,hb⟩⟩ := upg_spec hu
  · subst b
    obtain ⟨r,c,hc⟩ := anchor X hu
    have e := hc.eq.symm.trans hc.shape
    have hr₁ := e1_of_col e
    have hr₂ := e2_of_col e
    have hr' := par1_entry_lt hc.par
    have hc' := hc.earlier
    have := X.z2 (y+1)
    have nn : Neighbors M r c (y+1) :=
      ⟨hc.left,hc.right,by omega,hc.next,hc.eq,by omega,by omega⟩
    have hnext := deeper H.std g hd hj ht hx hy hc
    obtain ⟨a,hab,hax,hua⟩ := pull g hd hj hx hy ht h₁ h₂ hc.par hc.same hc.shape hc.above hc.earlier hnext
    rw [jump_value H.std hv g hd hj ht hx hab hax hua]
    have small := ((h.rank y hyl).2.2 h₁).2.1 h₂ _ hu
    have := H.len
    have ho := target_open H.std hax hua
    rw [hx] at ho
    have hfix : (valuation M).v c = (valuation (M.take p)).v c := by
      by_cases hda : d ≤ a
      · have := g.before
        have he := (g.insert hd hj ht).top hda (by rw [List.length_take];omega)
        rw [hab] at he
        exact fixed_step H (by omega : j+t ≤ p) (by omega) (by rw [he];exact ho)
      rw [shk,if_neg hda] at hab
      subst c
      exact fixed_step H (by have := g.before;omega : d+t ≤ p) (by omega) ho
    exact (prev nn small).trans_eq hfix.symm
  have he₀ := upg_climb_e0 hu (by omega)
  obtain ⟨a,hab,hax,hua⟩ := pull g hd hj hx hy ht h₁ h₂ hp hq he ha hb (by omega)
  exact (jump_value H.std hv g hd hj ht hx hab hax hua).symm.le

theorem plain (hs : standard M) (hv : Prior M) (hl : u ≤ M.length) (hy : y < u)
    (h₂ : entry M 2 y = 0) (hu : upg M y = none) :
    (valuation M).v y = (valuation (M.take u)).v y := by
  have ht := Sibling.take (i:=u) hs
  have hyl : y < (M.take u).length := by rw [List.length_take];omega
  have he : upg (M.take u) y = none := by
    cases he : upg (M.take u) y with
    | none => rfl
    | some b =>
      have hh := (upg_of_take he).2
      rw [hu] at hh
      contradiction
  have hp : vOpt (valuation M) (par M 1 y) =
      vOpt (valuation (M.take u)) (par (M.take u) 1 y) := by
    rw [par_take _ _ _ hy]
    cases hp : par M 1 y with
    | none => rfl
    | some b =>
      exact (read_prefix hs hv hy (par_lt _ _ _ _ hp) hl
        (.inl (by rw [par_take _ _ _ hy,hp]))).symm
  rw [((consistent hs.1 hs.2) y (by omega)).2,((consistent ht.1 ht.2) _ hyl).2]
  unfold vRhs
  rw [entry_take M 1 hy,entry_take M 2 hy,h₂,hu,he,hp,if_pos (rfl : (0:Nat) = 0)]
  rfl

theorem forward_left (hs : standard M) (hv : Prior M) (g : Gap M d j t)
    (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hs' : s+1 < t) (hu : upg M (j+s) = some (j+s+1)) :
    (valuation (M.take (d+t+1))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s+1) := by
  have hdj := g.before
  have hl := g.size
  have ins := g.insert hd hj (by omega)
  have hh := ins.upgrade (a:=d+s) (by omega) (by rw [List.length_take];omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega,
      upg_take M (by omega : j+s+1 < j+t),hu,upg_take M (by omega : d+s+1 < d+t)] at hh
  have ht : upg (M.take (d+t+1)) (d+s) = some (d+s+1) := by
    rw [upg_take M (by omega : d+s+1 < d+t+1)]
    apply (option_map_inj (shk_inj d (j-d))).mp
    rw [← hh,shk,if_pos (by omega)]
    exact congrArg some (by omega)
  have hts := Sibling.take (i:=d+t+1) hs
  have hg := (hv (d+t+1) (by omega)).1.1
  have hlt : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hz : entry (M.take (d+t+1)) 2 (d+s) = 0 := by
    have := (sInvXJ_std hts.1 hts.2).1.z2 (d+s)
    have := (upg_e12 ht).2
    omega
  exact v_upg_eq (consistent hts.1 hts.2) hlt (upg_e12 ht).1 hz ht (vOpt_ot hg hlt)
    (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)

/-- At a bottom-zero column the only recursive comparison is a
forward reference strictly within the common block. -/
theorem zero (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Gap M d j t) (hd : d ∈ children M i) (hj : j ∈ children M i)
    (hst : s < t) (hr : rk false (j+s) < rk true n)
    (prev : Before M p rk (rk false (j+s))) (hz : entry M 2 (j+s) = 0)
    (ih : s+1 < t → upg M (j+s) = some (j+s+1) →
      rk false (j+s+1) < rk false (j+s) →
      (valuation M).v (j+s+1) ≤ (valuation (M.take (d+t+1))).v (d+s+1)) :
    (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) := by
  have hl := g.size
  have hm : j+s < M.length := by omega
  have hb := ((synced H.std hv hd hj g).baseline H.std hv g.before hl hst).2
  cases hu : upg M (j+s) with
  | none =>
    rw [plain H.std hv hl.le (by omega : j+s < j+t) hz hu]
    exact hb
  | some b =>
    rcases lt_or_eq_of_le (show s+1 ≤ t from hst) with hs|hs
    · have h₁ := (upg_e12 hu).1
      rw [upgraded h hm hr h₁ hz hu]
      rcases (upg_spec hu) with ⟨_,_,_,_,rfl|⟨_,hbl⟩⟩
      · rw [forward_left H.std hv g hd hj hs hu]
        exact ih hs hu (((h.rank _ hm).2.2 h₁).2.1 hz _ hu)
      have ht := Sibling.take (i:=j+t) H.std
      have hg := (hv (j+t) hl).1.1
      have hy : j+s < (M.take (j+t)).length := by rw [List.length_take];omega
      have hu' := (upg_take M (by omega : j+s+1 < j+t)).trans hu
      have hz' : entry (M.take (j+t)) 2 (j+s) = 0 := by rwa [entry_take M _ (by omega : j+s < j+t)]
      have eq := v_upg_eq (consistent ht.1 ht.2) hy (upg_e12 hu').1 hz' hu'
        (vOpt_ot hg hy) (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)
      exact (eq.trans (read_prefix H.std hv (by omega) hbl hl.le (.inr hu'))).symm.le.trans hb
    exact at_jump H hv h g hd hj (by omega) (by omega) (by omega) hr prev hu

#print axioms frozen
#print axioms pull
#print axioms jump_value
#print axioms at_jump
#print axioms zero
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
