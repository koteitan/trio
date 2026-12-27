import Inverse.Peel

/-! # The exponent of a countable principal term

The syntactic logarithm removes the last application of Ytosk's omega.
The large-argument case separates the initial uncountable part of the
argument from its countable tail.
-/
namespace Ytosk.Inverse.Logarithm
open T
variable {x y p r g b : T}

def exponent (b : T) : T :=
  if b < Om one then b else
  let u := split b (Om one)
  if psi z u.1 z < head u.2 then u.2 else psi z u.1 u.2

theorem split_whole : ∀ {p : T}, (∀ q ∈ summands p, ¬ q < Om one) →
    split p (Om one) = (p,z)
  | z,_ => rfl
  | psi a b c,h => by
    have hh := h _ List.mem_cons_self
    have ih := split_whole (p := c) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [split,if_neg (by exact hh),ih]

theorem cut_ot (ho : isOT (psi z (app p r) z) = true) : isOT (psi z p z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,isOT_app_left (isOT_arg ho),rfl,z_le _,?_⟩
  intro g hg
  have hlt := comps_lt ho g (by rw [comps_app]; exact List.mem_append_left _ hg)
  by_contra! h
  obtain ⟨t,he,_⟩ := le_between_app (x := z) (by rwa [app_z_right]) hlt.le
  have hh := size_comps hg
  rw [he,size_app] at hh; omega

theorem middle (hp : split p (Om one) = (p,z)) (hb : split b (Om one) = (p,r))
    (hl : p < g) (hu : g < b) :
    (split g (Om one)).1 = p ∧ (split g (Om one)).2 ≠ z := by
  have h1 := split_mono (Om one) hl
  have h2 := split_mono (Om one) hu
  rw [hp] at h1
  rw [hb] at h2
  simp only at h1 h2
  rcases h1 with h1|⟨h1,h3⟩
  · exact (lt_irrefl _ (h1.trans_le (h2.elim le_of_lt (fun h => h.1.le)))).elim
  exact ⟨h1.symm,h3.ne'⟩

theorem omit_head (ho : isOT (psi z (app p r) z) = true)
    (hp : split p (Om one) = (p,z)) (hb : split (app p r) (Om one) = (p,r))
    (hl : Om one ≤ p) (hr : head r < Om one) (hg : psi z p z < head r) :
    omega r = psi z (app p r) z := by
  cases r with
  | z => exact (not_lt_z _ hg).elim
  | psi a g c =>
    change psi a g z < psi one z z at hr
    have ha : a = z := lt_one_iff.mp ((psi_lt_psi_z_iff.mp hr).resolve_right
      (fun h => not_lt_z _ h.2))
    subst a
    have hu := comps_lt ho g (by rw [comps_app]; simp [comps,lt_z_false])
    have hpg : p < g := ((psi_lt_psi_z_iff.mp hg).resolve_left (lt_irrefl' _)).2
    obtain ⟨hs,hn⟩ := middle hp hb hpg hu
    have he : ¬ psi z g c < E0 := fun h => (hl.trans hpg.le).not_gt (below_E0 h).2
    rw [omega_big (isOT_app_right (isOT_arg ho)) he]
    change psi z (app (split g (Om one)).1
      (if (split g (Om one)).2 = z then c else psi z g c)) z = _
    rw [hs,if_neg hn]

theorem insert_head (ho : isOT (psi z (app p r) z) = true)
    (hp : split p (Om one) = (p,z)) (hl : Om one ≤ p) (hg : ¬ psi z p z < head r) :
    isOT (psi z p r) = true ∧ omega (psi z p r) = psi z (app p r) z := by
  have ht := isOT_psi_iff.mp (cut_ot ho)
  have hh : isOT (psi z p r) = true := isOT_psi_iff.mpr
    ⟨rfl,ht.2.1,isOT_app_right (isOT_arg ho),le_of_not_gt hg,ht.2.2.2.2⟩
  refine ⟨hh,?_⟩
  have he : ¬ psi z p r < E0 := fun h => hl.not_gt (below_E0 h).2
  rw [omega_big hh he]
  change split p (psi (succ z) z z) = (p,z) at hp
  rw [hp]; simp

theorem inverse (ho : isOT (psi z b z) = true) :
    isOT (exponent b) = true ∧ exponent b < Om one ∧ omega (exponent b) = psi z b z := by
  unfold exponent
  split
  · rename_i h
    exact ⟨isOT_arg ho,h,omega_small (arg_lt_E0 ho h)⟩
  rename_i hn
  have ha := split_app (Om one) b
  have hh := split_fst_ge (Om one) b
  have hl := split_snd_head (Om one) b
  generalize hs : split b (Om one) = u at *
  obtain ⟨p,r⟩ := u
  simp only at ha hh hl ⊢
  subst b
  have hp := split_whole hh
  have hl' : head r < Om one := hl.elim (fun h => by rw [h]; exact z_lt_psi _ _ _) id
  have ht : Om one ≤ p := by
    cases p with
    | z => exact (hn (lt_of_head_lt hl')).elim
    | psi a b c => exact (le_of_not_gt (hh _ List.mem_cons_self)).trans (head_le_self (psi a b c))
  split
  · rename_i hg
    exact ⟨isOT_app_right (isOT_arg ho),lt_of_head_lt hl',omit_head ho hp hs ht hl' hg⟩
  rename_i hg
  have he := insert_head ho hp ht hg
  exact ⟨he.1,psi_lt_psi.mpr (.inl (by decide : z < one)),he.2⟩


theorem omega_shape (ho : isOT x = true) (hl : x < Om one) :
    ∃ b, omega x = psi z b z := by
  have hu := omega_lt_omega ho (by decide : isOT (Om one) = true) hl
  rw [show omega (Om one) = Om one by decide] at hu
  have hs : ∃ a b, omega x = psi a b z := by
    unfold omega
    split
    · exact ⟨_,_,rfl⟩
    cases x with
    | z => exact ⟨z,z,rfl⟩
    | psi => exact ⟨_,_,rfl⟩
  obtain ⟨a,b,he⟩ := hs
  rw [he] at hu
  have ha : a = z := lt_one_iff.mp ((lt_om_iff.mp hu).resolve_left (by simp))
  exact ⟨b,by rwa [ha] at he⟩

theorem omega_reflect (hx : isOT x = true) (hy : isOT y = true) :
    omega x < omega y ↔ x < y := by
  refine ⟨fun h => ?_,omega_lt_omega hx hy⟩
  rcases lt_trichotomy x y with h'|rfl|h'
  · exact h'
  · exact (lt_irrefl' _ h).elim
  exact (h.not_gt (omega_lt_omega hy hx h')).elim

theorem unique (hx : isOT x = true) (he : omega x = psi z b z) : exponent b = x := by
  obtain ⟨ho,_,ht⟩ := inverse (he ▸ isOT_omega hx)
  exact le_antisymm (le_of_not_gt fun h => (omega_lt_omega hx ho h).ne (he.trans ht.symm))
    (le_of_not_gt fun h => (omega_lt_omega ho hx h).ne (ht.trans he.symm))

open Googology Googology.Notation.ExBuchholz Ordinal
open BMRank (value value_lt head_eq value_inj head_ot)
open scoped Ordinal

theorem below (ho : isOT x = true) (hl : x < Om one) : value x < Common.ceiling :=
  Common.term_below ⟨writeTerm x,(read_ot _).mp (by simpa using ho),
    (read_lt _ _).mp (by rw [read_write]; exact hl)⟩

theorem realizes {d : Ordinal.{0}} (hl : d < Common.ceiling) :
    ∃ t, isOT t = true ∧ t < Om one ∧ value t = d := by
  obtain ⟨a,ha⟩ := Common.terms.surjective ⟨d,hl⟩
  refine ⟨readTerm a.1,(read_ot _).mpr a.2.1,(read_lt _ _).mpr a.2.2,?_⟩
  rw [value,write_read]; exact congrArg Subtype.val ha

theorem of_power {d : Ordinal.{0}} (hl : ω ^ d < Common.ceiling) :
    ∃ t, isOT t = true ∧ t < Om one ∧ value (omega t) = ω ^ d := by
  obtain ⟨s,hs,hb,he⟩ := realizes hl
  have hn : value s ≠ 0 := he.symm ▸ (opow_pos d omega0_pos).ne'
  have hv := head_eq hs hn
  rw [he,log_opow one_lt_omega0,← he] at hv
  have hh := value_inj (head_ot hs) hs hv
  cases s with
  | z => exact (hn Term.val_nil).elim
  | psi a b c =>
    have ha : a = z := lt_one_iff.mp ((lt_om_iff.mp hb).resolve_left (by simp))
    subst a
    rw [← hh] at hs he
    obtain ⟨ho,hl',hg⟩ := inverse (b := b) hs
    exact ⟨_,ho,hl',by rw [hg]; exact he⟩

theorem value_omega (hx : isOT x = true) (hl : x < Om one) :
    value (omega x) = ω ^ value x := by
  induction x using WellFounded.induction (InvImage.wf value Ordinal.lt_wf) with
  | h x ih =>
    obtain ⟨b,hb⟩ := omega_shape hx hl
    have ho := isOT_omega hx
    have hu : omega x < Om one := by rw [hb]; exact psi_lt_psi.mpr (.inl (by decide : z < one))
    have hv : value (omega x) = Ord.psi (value b) 0 := by
      simp [hb,value,writeTerm,Term.val_cons]
    obtain ⟨d,hd⟩ := Ord.exists_opow_of_principal (Ord.isPrincipal_add_psi (value b) 0)
      (Ord.psi_pos _ _).ne'
    have he := hv.trans hd
    rcases lt_trichotomy d (value x) with h|h|h
    · obtain ⟨y,hy,hc,hh⟩ := realizes (h.trans (below hx hl))
      have ht : value y < value x := hh.trans_lt h
      have hm := ih y ht hy hc
      rw [hh,← he] at hm
      exact (((value_lt (isOT_omega hy) ho).mpr
        (omega_lt_omega hy hx ((value_lt hy hx).mp ht))).ne hm).elim
    · exact he.trans (by rw [h])
    · have ht : ω ^ value x < value (omega x) := by
        rw [he]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr h
      obtain ⟨y,hy,hc,hh⟩ := of_power (ht.trans (below ho hu))
      have hyx := (omega_reflect hy hx).mp ((value_lt (isOT_omega hy) ho).mp (hh.trans_lt ht))
      have hs := (value_lt hy hx).mpr hyx
      have hm := ih y hs hy hc
      exact (((opow_lt_opow_iff_right one_lt_omega0).mpr hs).ne (hm.symm.trans hh)).elim


theorem value_exponent (ho : isOT (psi z b z) = true) :
    value (exponent b) = log ω (value (psi z b z)) := by
  obtain ⟨hx,hl,he⟩ := inverse ho
  rw [← he, value_omega hx hl,log_opow one_lt_omega0]

theorem index (A : BMRank.Single) (hb : evaluate A.1.1 = psi z b z) :
    BMRank.Correct A.1 ↔ isOT (psi z b z) = true ∧ BMRank.idx A = value (exponent b) := by
  rw [BMRank.index_iff,hb]
  exact and_congr_right fun ho => by rw [value_exponent ho]

theorem principal_iff (ho : isOT (psi z b z) = true) :
    ω ^ value (psi z b z) = value (psi z b z) ↔ omega (psi z b z) = psi z b z := by
  rw [← value_omega ho (psi_lt_psi.mpr (.inl (by decide : z < one)))]
  exact ⟨value_inj (isOT_omega ho) ho,congrArg value⟩

#print axioms inverse
#print axioms value_omega
#print axioms value_exponent
#print axioms index
end Ytosk.Inverse.Logarithm
