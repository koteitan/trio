import Inverse.VaultReturnChainTrace

/-! # Bottom-zero comparisons for iterated returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Chain
theorem deeper_shift (hs : standard M) (g : Chain M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hc : Anchor M y m c) :
    entry M 0 c < entry M 0 (x+1) + (entry M 0 j - entry M 0 d) := by
  have ht := g.pos
  rcases g.branch with gap|⟨_,_,path,_⟩
  · exact Split.deeper_shift hs gap hx hy hc
  have X := (sInvXJ_std hs.1 hs.2).1
  have hl := g.size
  have hdj := g.before
  have hd := g.offset hs
  have hcy := hc.earlier
  have hfloor := anc0_interval path (x+1) (by omega) (by omega)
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

theorem at_jump (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Chain M d j t)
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
    obtain ⟨val,op⟩ := g.route.target H.std hv hx hy
      (show Candidate M y c _ from ⟨h₁,h₂,⟨_,hc.par,hc.same,hc.shape⟩,hc.above,hc.earlier,hnext⟩)
    have small := ((h.rank y hyl).2.2 h₁).2.1 h₂ _ hu
    have := H.len
    rw [val]
    exact (prev nn small).trans_eq (fixed_step H (by omega) (by omega) op).symm
  have he₀ := upg_climb_e0 hu (by omega)
  exact (g.route.target H.std hv hx hy
    (show Candidate M y b _ from ⟨h₁,h₂,⟨_,hp,hq,he⟩,ha,hb,by omega⟩)).1.symm.le


theorem forward_left (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hs' : s+1 < t) (hu : upg M (j+s) = some (j+s+1)) :
    (valuation (M.take (d+t+1))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s+1) := by
  rcases g.branch with gap|⟨_,_,_,tr⟩
  · exact Split.forward_left hs hv gap hs' hu
  have hdj := g.before
  have hl := g.size
  have hh := tr.upgrade (a:=s) (b:=s+1) (by omega)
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
    (g : Chain M d j t)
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



#print axioms zero
end Chain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
