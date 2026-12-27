import Inverse.GroveCut
import Inverse.WeakTrain

/-! # A bound on the unnormalized suffix at the root -/
namespace Ytosk.Inverse.Grove
open T Levels Forest
open Normal (feed)
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy)
variable {a x y v b w u t g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}

theorem edge_le (h : Ramp.Edge a x b r y) (hb : b ≠ z) :
    app b (node r y) ≤ feed a b r y := by
  rcases h.view with hf|⟨hm,ha,hv,hf,_⟩
  · exact (hf.append (.inl hb)).symm.le
  rw [Ramp.feed_first hf.child ha hv]
  have hh := (Ramp.mass_high hm r).lo
  have he := hiP_loP (idx r) b
  rw [hh,app_z_right] at he
  have hs : hiP (idx r) b < hiP (idx r) y ∨
      (hiP (idx r) b = hiP (idx r) y ∧ loP (idx r) b < loP (idx r) y) :=
    split_mono (Om (succ (idx r))) hv
  rw [he,hh] at hs
  rcases hs with hl|⟨hl,ht⟩
  · refine (app_lt_of_lt hl (fun q hq => ?_)).le.trans (le_app_self _ _)
    exact lt_of_lt_of_le (show node r y < Om (succ (idx r)) from
      psi_lt_psi_z_iff.mpr (.inl (lt_succ_iff.mpr le_rfl)))
      (le_of_not_gt (split_fst_ge _ _ q hq))
  rw [if_neg ht.ne',hl]

theorem Run.left (h : Run g z d L x b) (hg : g ≠ z) : ∃ q, x = app g q ∧ x ≤ b := by
  induction L using WellFounded.induction (measure (fun L : Mat => L.length)).wf generalizing x b with
  | h K ih =>
    cases h with
    | root => exact ⟨z,(app_z_right _).symm,le_rfl⟩
    | @snoc _ x b w u v r _ L R M hp _ _ _ hf =>
      obtain ⟨q,he,hl⟩ := ih L (by change L.length < (L ++ (d,r+1,0)::(R ++ liftBy (d+1) M)).length;simp) hp
      have hb : b ≠ z := by
        intro hh
        rw [hh,he] at hl
        exact hg (app_eq_z (le_antisymm hl (z_le _))).1
      refine ⟨app q (node r (app u v)),by rw [he,app_assoc],le_trans ?_ (edge_le hf hb)⟩
      rw [← add_eq_app hf.raw,← add_eq_app hf.ordered]
      exact add_le_add_right _ (isOT_app_left hf.ordered) hf.child hl

namespace Bounded
theorem data (s : Weak.Base P g) (hg0 : g ≠ z)
    (hp : ∀ p ∈ summands (Snoc.arg P), head u ≤ p)
    (h : Rep P g N t) (hs : standard N) (ho : isOT t = true)
    (hl : t ≤ psi z (app g u) z) : Roots N t := by
  obtain ⟨M,y,hg,rfl,rfl⟩ := h
  by_cases hm : M = []
  · subst M;rw [List.append_nil,hg.empty];exact s.tree.data.2.2
  obtain ⟨L,x,b,N,v,rfl,rfl,hf,ht,hv⟩ := hg.unpack
  obtain ⟨q,hq,hb⟩ := hf.left hg0
  have hr := hf.read.1 (Deep.ground ht _) hv
  have hn : head (app q v) ≤ head u := by
    have hx : app x v ≤ app b v := by
      rw [← add_eq_app hv,← add_eq_app (isOT_arg ho)]
      exact add_le_add_right _ (isOT_app_left (isOT_arg ho)) (isOT_app_right hv) hb
    have hy : app b v ≤ app g u :=
      le_of_not_gt fun he => hl.not_gt (psi_lt_psi.mpr (.inr (.inl ⟨rfl,he⟩)))
    rw [hq,app_assoc] at hx
    have hu : app q v ≤ u := le_of_not_gt fun he => (hx.trans hy).not_gt ((app_lt_app_left_iff g).mpr he)
    exact hu.eq_or_lt.elim (fun he => he ▸ le_rfl) head_le_of_lt

  rw [hq,app_assoc] at hr
  have he : spArg z g (app q v) = app b v := by
    have hh := Ytosk.sp_fold v b ho
    rw [sp_eq_spArg] at hh
    have hu := hf.read.2
    rw [hq,spArg_app] at hu
    have hg' : spArg z z g = g := by
      have hv' := Ytosk.sp_fold g z s.tree.data.2.2.ot
      rw [sp_eq_spArg] at hv'
      exact (psi.inj hv').2.1
    rw [hg'] at hu
    rw [spArg_app,hu,(psi.inj hh).2.1]
  have hr' : Deep.Reading 1 (L ++ liftBy 1 N) (app q v) := by
    generalize he : app g (app q v) = u at hr
    cases hr with
    | @root _ y h =>
      have hx : app q v = y := by
        rcases lt_trichotomy (app q v) y with hh|hh|hh
        · exact ((app_lt_app_left_iff g).mpr hh).ne he |>.elim
        · exact hh
        exact ((app_lt_app_left_iff g).mpr hh).ne he.symm |>.elim
      rw [hx];exact h
  have ha := hr'.shape.atomic s.atomic
  have hu := Weak.Marked.raw hr'.simple s (fun p h => hn.trans (hp _ h)) hm hs
  have hh := Weak.root_formula ha hs.1 hs.2
  rw [hu,spArg_app,s.normal,he] at hh
  rw [← hh]
  exact atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hh];exact ho)


#print axioms data
end Bounded
end Ytosk.Inverse.Grove
