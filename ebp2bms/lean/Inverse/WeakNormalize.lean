import Inverse.WeakFold

/-! # The normalization map is idempotent even on arbitrary raw syntax -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}


theorem lower_lt (hf : Flat s y) (he : app p d = y) (hd : d ≠ z)
    (hl : head d < Om (succ s)) : d < psi s y z := by
  cases d with
  | z => contradiction
  | psi u v c =>
    have ht : u ≤ s := lt_succ_iff.mp ((psi_lt_psi_z_iff.mp
      (show psi u v z < psi (succ s) z z from hl)).resolve_right (fun h => not_lt_z _ h.2))
    rcases ht.eq_or_lt with rfl|h
    · refine psi_lt_psi.mpr (.inr (.inl ⟨rfl,hf ?_ (lt_irrefl _)⟩))
      rw [← he,summands_app];exact List.mem_append_right _ List.mem_cons_self
    exact psi_lt_psi.mpr (.inl h)

theorem replacement (hs : Form s) (hy : Form y) (hf : Flat s y) (a : T) :
    Form (H s y) ∧ Flat a (H s y) := by
  rw [H,add_one_eq_app,← succ,hy.cut_eq]
  have he := split_app (Om (succ s)) y
  have hu := split_fst_ge (Om (succ s)) y
  have hl := split_snd_head (Om (succ s)) y
  generalize split y (Om (succ s)) = pr at he hu hl ⊢
  obtain ⟨p,d⟩ := pr
  dsimp only at he hu hl ⊢
  have hp : Form p := Form.left (show Form (app p d) from he.symm ▸ hy)
  have ht : ∀ {u v}, psi u v z ∈ summands p → v < y := by
    intro u v hv
    apply hf
    · rw [← he,summands_app];exact List.mem_append_left _ hv
    intro h
    exact hu _ hv (psi_lt_psi.mpr (.inl (h.trans (lt_succ_self s))))
  by_cases hd : d = z
  · rw [hd,app_z_right] at he
    subst p
    have h0 : sub (psi s y z) (psi s y z) = z := by
      simp only [sub];rw [if_neg (show ¬ lt (psi s y z) (psi s y z) = true from lt_irrefl' _)]
    rw [h0,add_z_right]
    exact ⟨hy,fun h _ => ht h⟩
  have hpy : p < y := by rw [← he];exact lt_app_of hd
  have hsub : sub (psi s y z) (psi s p z) = psi s y z := by
    simp only [sub];exact if_pos (show lt _ _ = true from
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hpy⟩) : psi s p z < psi s y z))
  have hg : ∀ q ∈ summands p, head (psi s y z) ≤ q := fun q hq =>
    le_trans (psi_lt_psi.mpr (.inl (lt_succ_self s)) : psi s y z < Om (succ s)).le
      (le_of_not_gt (hu q hq))
  have hx : y < app p (psi s y z) := he.symm.trans_lt
    ((app_lt_app_left_iff _).mpr (lower_lt hf he hd (hl.resolve_left hd)))
  rw [hsub,sum_eq hg]
  refine ⟨hp.append (.cons hs hy .zero (z_le _) hf) hg,?_⟩
  intro u v hv _
  rw [summands_app] at hv
  rcases List.mem_append.mp hv with h|h
  · exact (ht h).trans hx
  obtain ⟨rfl,rfl,_⟩ := T.psi.inj (List.mem_singleton.mp h)
  exact hx

theorem append_flat (hb : Flat a b) (h : ¬ (lt b y = true ∧ lt (psi a z z) (psi s y c) = true)) :
    Flat a (add b (psi s y z)) := by
  have hh := lt_add_principal s y b
  intro u v hv ha
  have mem (p : T) : psi u v z ∈ summands (add p (psi s y z)) →
      psi u v z ∈ summands p ∨ psi u v z = psi s y z := by
    induction p with
    | z => exact fun h => .inr (List.mem_singleton.mp h)
    | psi d e f _ _ ih =>
      rw [add_psi_psi]
      split
      · exact fun h => .inr (List.mem_singleton.mp h)
      intro ht
      rcases List.mem_cons.mp ht with ht|ht
      · exact .inl (List.mem_cons.mpr (.inl ht))
      exact (ih ht).imp_left (List.mem_cons_of_mem _)
  rcases mem b hv with hm|hm
  · exact (hb hm ha).trans hh
  obtain ⟨rfl,rfl,_⟩ := T.psi.inj hm
  apply lt_of_le_of_lt _ hh
  apply le_of_not_gt
  intro hl
  apply h
  refine ⟨hl,?_⟩
  change psi a z z < _
  rcases (le_of_not_gt ha).eq_or_lt with rfl|ha
  · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(z_le _).trans_lt hl⟩))
  exact psi_lt_psi.mpr (.inl ha)

theorem normal_sp (ha : Form a) (hx : Form x) (hb : Form b) (hf : Flat a b) : Form (sp a b x) := by
  induction hx generalizing b with
  | zero => exact .cons ha hb .zero (z_le _) hf
  | @cons s y c hs hy hc hl hg _ _ ih =>
    rw [sp]
    split
    · have hh := replacement hs hy hg a
      exact ih hh.1 hh.2
    exact ih (hb.plus (.cons hs hy .zero (z_le _) hg)) (append_flat hf (by assumption))

theorem normal (x : T) : Form (sf x) := by
  induction x with
  | z => exact .zero
  | psi a b c ha hb hc =>
    rw [sf]
    exact (normal_sp ha hb .zero (by intro _ _ h;contradiction)).plus hc

theorem idempotent (x : T) : sf (sf x) = sf x := (normal x).fixed

theorem fixed_iff : sf x = x ↔ Form x :=
  ⟨fun h => h ▸ normal x, Form.fixed⟩

#print axioms idempotent
#print axioms fixed_iff
end Ytosk.Inverse.Weak

