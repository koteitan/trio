import Inverse.VaultReturnWindow

/-! # Pulling a reference back across a depth shift

At the last common column the upgrade may point to the first
different column. The previous sibling of that target, or a
backward target itself, supplies the left reference.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut.Split
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem top (g : Split M d j t) (hd : d ≤ a) (ha : a < d+t) :
    topped (M.take (j+t)) (shk d (j-d) a) = topped (M.take (d+t)) a := by
  have := g.before
  have := g.size
  rcases g.origin with ⟨i,hd',hj,h⟩|⟨f,hi,hj,h⟩
  · exact (h.insert hd' hj g.pos).top hd (by rw [List.length_take];omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hd];omega]
  exact (initial_lift f hi hj h).top (by omega)

theorem trace (hs : standard M) (g : Split M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t)
    (h₁ : entry M 1 y ≠ 0) (h₂ : entry M 2 y = 0)
    (hp : par M 1 y = some m) (hq : par M 1 b = some m)
    (he : col M b = (entry M 0 m + 1,entry M 1 y,entry M 2 m + 1))
    (ha : Anc0 M b y) (hb : b < y)
    (hn : entry M 0 b < entry M 0 (x+1) + (entry M 0 j - entry M 0 d)) :
    ∃ a, shk d (j-d) a = b ∧ a < x ∧ upg M x = some a := by
  have hdj := g.before
  have ht := g.pos
  have hl := g.size
  have X := (sInvXJ_std hs.1 hs.2).1
  rcases g.origin with ⟨i,hd,hj,h⟩|⟨f,hi,hj,h⟩
  · rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2] at hn
    exact pull h hd hj hx hy ht h₁ h₂ hp hq he ha hb (by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ y by omega)
  obtain rfl : x = d+v := by omega
  have tr := initial_lift f hi hj h
  have hp₀ := g.weak hs (by omega : v < t)
  rw [par_take M 1 _ (by omega),hp,par_take M 1 _ (by omega)] at hp₀
  have hmb := par_lt _ _ _ _ hq
  have hby := anc0_of_take (tr.left.tree v (by omega))
  have hm := e0_of_col he
  have hpar := par0_of_upgshape hq hm
  have h₁' := (g.same v (by omega)).2.1.trans_ne h₁
  have h₂' := (g.same v (by omega)).2.2.trans h₂
  have hne : j ≠ b := by
    intro h'
    have := e2_of_col he
    subst b
    omega
  by_cases hext : b < j
  · have hmi := f.weak hby hp (by omega)
    have hbi : b < d := by
      have := anc0_e0_lt (f.path) hdj.ne
      have := anc0_e0_lt (earlier_path (f.path.trans hby) (anc0_of_par M 1 _ _ hp) hmi.le) hmi.ne
      by_contra! hh
      have hl' := earlier_path hby ha hext.le
      have hdb := earlier_path hl' f.path hh
      have hne' : d ≠ b := by intro e;have := e2_of_col he;subst b;omega
      have := anc0_e0_lt hdb hne'
      omega
    have hax := earlier_path (f.path.trans hby) ha hbi.le
    have hp' : par M 1 (d+v) = some m := by
      apply (option_map_inj (shk_inj d (j-d))).mp
      rw [← hp₀,shk,if_neg (by omega)]
    have hh := deep_left f hdj g.same (d+v+1) (by omega) (by omega)
    have := anc0_e0_lt hax hbi.ne
    rw [← (g.same v (by omega)).2.1] at he
    exact ⟨b,by rw [shk,if_neg (by omega)],by omega,upg_of_anc_target (by omega) h₁' h₂'
      hp' hq he (hax.trans (anc0_of_take (tr.right.tree v (by omega)))) (by omega) (by omega)⟩
  have hmb' := (anc0_par (earlier_path ha hby (by omega)) hne hpar).le
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ b by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hmb'
  have shift (a) : shk d (j-d) (d+a) = j+a := by rw [shk,if_pos (by omega)];omega
  have parent {a} (ha : a < t) (hp : par M 1 (j+a) = some (j+u)) :
      par M 1 (d+a) = some (d+u) := by
    have hq' := g.weak hs ha
    rw [par_take M 1 _ (by omega),hp,par_take M 1 _ (by omega)] at hq'
    apply (option_map_inj (shk_inj d (j-d))).mp
    rw [← hq',shift]
  have he' : col M (d+r) = (entry M 0 (d+u)+1,entry M 1 (d+v),entry M 2 (d+u)+1) := by
    rw [col_eq_entries] at he ⊢
    have := g.same r (by omega)
    have := g.same u (by omega)
    have := g.same v (by omega)
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨by omega,by omega,by omega⟩
  have ha' : Anc0 (M.take (j+t)) (j+r) (j+v) :=
    (anc0_congr_le (B:=j+v) (fun _ h => par_take M 0 _ (by omega : _ < j+t)) le_rfl).mpr ha
  have := (g.same u (by omega)).1
  have := anc0_e0_lt f.path hdj.ne
  exact ⟨d+r,shift r,by omega,upg_of_anc_target (by omega) h₁' h₂'
    (parent (by omega) hp) (parent (by omega) hq) he'
    (anc0_of_take (tr.ancestor (by omega) ha')) (by omega) (by omega)⟩

theorem deeper_shift (hs : standard M) (g : Split M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hc : Anchor M y m c) :
    entry M 0 c < entry M 0 (x+1) + (entry M 0 j - entry M 0 d) := by
  have ht := g.pos
  rcases g.origin with ⟨i,hd,hj,h⟩|⟨f,hi,hj,h⟩
  · have := deeper hs h hd hj ht hx hy hc
    omega
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have hdj := g.before
  have hd := anc0_e0_lt f.path hdj.ne
  have hcy := hc.earlier
  have hfloor := deep_left f hdj g.same (x+1) (by omega) (by omega)
  by_cases hle : c ≤ j
  · rcases lt_or_eq_of_le hle with hlt|rfl
    · have := anc0_e0_lt (anc_between hc.above j hlt.le (by omega)) hlt.ne
      omega
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ c)
  obtain ⟨h₀,h₁,h₂⟩ := g.same r (by omega)
  have hlt := g.drop
  rw [← hy,← hc.eq,entry_col M (j+r)] at hlt
  simp only [TRIO.collt,← hx] at hlt
  by_contra! hn
  have hh : entry M 0 (x+1) = entry M 0 (d+r) := by omega
  have hpar : ∃ a, par M 0 (d+r) = some a := by
    exact par0_some_of (M:=M) (by omega : 0 < d+r) (by rw [X.e00];omega)
  obtain ⟨a,hp⟩ := hpar
  have hw (v) (ha : d+r < v) (hv : v < x+1) : entry M 0 (d+r) < entry M 0 v := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ v by omega)
    have := (g.same w (by omega)).1
    have := anc0_interval hc.above (j+w) (by omega) (by omega)
    omega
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
  rw [entry_col M (x+1),entry_col M (d+r)] at le
  simp only [colLe] at le
  omega

theorem jump_value (hs : standard M) (hv : Prior M) (g : Split M d j t)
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
    have he := g.top hda (by rw [List.length_take] at ha;omega)
    rw [hab] at he
    rw [shk,if_pos hda] at hab
    refine (frozen hs hv (by omega : a < d+t) (by omega) hna).symm.trans
      (Eq.trans ?_ (frozen hs hv (by omega : b < j+t) (by omega) (he ▸ hna)))
    have val := (g.sync t le_rfl (a-d) (by omega)).2
    rw [show d+(a-d) = a by omega,show j+(a-d) = b by omega] at val
    exact val
  rw [shk,if_neg hda] at hab
  rw [hab]



theorem at_jump (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Split M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hr : rk false y < rk true n)
    (prev : Before M p rk (rk false y)) (hu : upg M y = some b) :
    (valuation M).v y ≤ (valuation (M.take (d+t+1))).v x := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hl := g.size
  have lt := g.drop
  rw [← hy,entry_col M (y+1)] at lt
  simp only [TRIO.collt,← hx] at lt
  have := g.pos
  have := g.before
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
    have hnext := deeper_shift H.std g hx hy hc
    obtain ⟨a,hab,hax,hua⟩ := trace H.std g hx hy h₁ h₂ hc.par hc.same hc.shape hc.above hc.earlier hnext
    rw [jump_value H.std hv g hx hab hax hua]
    have small := ((h.rank y hyl).2.2 h₁).2.1 h₂ _ hu
    have := H.len
    have ho := target_open H.std hax hua
    rw [hx] at ho
    have hfix : (valuation M).v c = (valuation (M.take p)).v c := by
      by_cases hda : d ≤ a
      · have := g.before
        have he := g.top hda (by omega)
        rw [hab] at he
        exact fixed_step H (by omega : j+t ≤ p) (by omega) (by rw [he];exact ho)
      rw [shk,if_neg hda] at hab
      subst c
      exact fixed_step H (by have := g.before;omega : d+t ≤ p) (by omega) ho
    exact (prev nn small).trans_eq hfix.symm
  have he₀ := upg_climb_e0 hu (by omega)
  obtain ⟨a,hab,hax,hua⟩ := trace H.std g hx hy h₁ h₂ hp hq he ha hb (by omega)
  exact (jump_value H.std hv g hx hab hax hua).symm.le


theorem forward_left (hs : standard M) (hv : Prior M) (g : Split M d j t)
    (hs' : s+1 < t) (hu : upg M (j+s) = some (j+s+1)) :
    (valuation (M.take (d+t+1))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s+1) := by
  rcases g.origin with ⟨i,hd,hj,h⟩|⟨f,hi,hj,h⟩
  · exact Cut.forward_left hs hv h hd hj hs' hu
  have hdj := g.before
  have hl := g.size
  have hh := (initial_lift f hi hj h).upgrade (a:=s) (b:=s+1) (by omega)
    (by rw [upg_take M (by omega : j+s+1 < j+t)];exact hu)
  rw [upg_take M (by omega : d+s+1 < d+t)] at hh
  have ht : upg (M.take (d+t+1)) (d+s) = some (d+s+1) := by
    rw [upg_take M (by omega : d+s+1 < d+t+1)]
    exact hh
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
    (g : Split M d j t)
    (hst : s < t) (hr : rk false (j+s) < rk true n)
    (prev : Before M p rk (rk false (j+s))) (hz : entry M 2 (j+s) = 0)
    (ih : s+1 < t → upg M (j+s) = some (j+s+1) →
      rk false (j+s+1) < rk false (j+s) →
      (valuation M).v (j+s+1) ≤ (valuation (M.take (d+t+1))).v (d+s+1)) :
    (valuation M).v (j+s) ≤ (valuation (M.take (d+t+1))).v (d+s) := by
  have hl := g.size
  have hm : j+s < M.length := by omega
  have hb := (g.sync.baseline H.std hv g.before hl hst).2
  cases hu : upg M (j+s) with
  | none =>
    rw [plain H.std hv hl.le (by omega : j+s < j+t) hz hu]
    exact hb
  | some b =>
    rcases lt_or_eq_of_le (show s+1 ≤ t from hst) with hs|hs
    · have h₁ := (upg_e12 hu).1
      rw [upgraded h hm hr h₁ hz hu]
      rcases (upg_spec hu) with ⟨_,_,_,_,rfl|⟨_,hbl⟩⟩
      · rw [forward_left H.std hv g hs hu]
        exact ih hs hu (((h.rank _ hm).2.2 h₁).2.1 hz _ hu)
      have ht := Sibling.take (i:=j+t) H.std
      have hg := (hv (j+t) hl).1.1
      have hy : j+s < (M.take (j+t)).length := by rw [List.length_take];omega
      have hu' := (upg_take M (by omega : j+s+1 < j+t)).trans hu
      have hz' : entry (M.take (j+t)) 2 (j+s) = 0 := by rwa [entry_take M _ (by omega : j+s < j+t)]
      have eq := v_upg_eq (consistent ht.1 ht.2) hy (upg_e12 hu').1 hz' hu'
        (vOpt_ot hg hy) (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)
      exact (eq.trans (read_prefix H.std hv (by omega) hbl hl.le (.inr hu'))).symm.le.trans hb
    exact at_jump H hv h g (by omega) (by omega) hr prev hu


#print axioms trace
#print axioms deeper_shift
#print axioms zero
end Ytosk.Inverse.Extension.Walk.Ranked.Cut.Split
