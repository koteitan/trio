import Inverse.VaultFlatSum

/-! # Stability of the cut in the argument of a collapsing function -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


theorem high (hc : cof t = .omega) (h : (split (fs t (natT 1)) w).2 = z)
    (hn : 1 ≤ n) : (split (fs t (natT n)) w).2 = z := by
  induction t with
  | z => contradiction
  | psi a b c ia ib ih =>
    cases c with
    | psi d e f =>
      rw [fs,split] at h ⊢
      split at h
      · contradiction
      · rename_i he;rw [if_neg he];exact ih hc h
    | z =>
      by_cases hs : isSucc b = true
      · have hb : b ≠ z := by rintro rfl;contradiction
        rw [fs,if_neg hb,if_pos hs,count_natT,mulT,mulT,app_z_right,split] at h
        rw [fs,if_neg hb,if_pos hs,count_natT]
        split at h
        · contradiction
        rename_i he
        clear hn ih ia ib
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [mulT,app_psi,split,if_neg he]
          exact ih
      have hf (k : Nat) : ∃ u v, fs (psi a b z) (natT k) = psi u v z := by
        rw [fs]
        by_cases hb : b = z
        · subst b
          have ha : a ≠ z := by rintro rfl;contradiction
          have hh : isSucc a ≠ true := by intro h';simp [cof,ha,h'] at hc
          rw [if_pos rfl,if_neg ha,if_neg hh]
          exact ⟨_,_,rfl⟩
        rw [if_neg hb,if_neg hs]
        cases cof b <;> simp only <;> (try split) <;> exact ⟨_,_,rfl⟩
      obtain ⟨u,v,h₁⟩ := hf 1
      obtain ⟨r,s,h₂⟩ := hf n
      have hh := (Nested.increasing hc).monotone hn
      rw [h₁,h₂] at hh
      rw [h₁,split] at h
      rw [h₂,split]
      split at h
      · contradiction
      · rename_i he
        rw [if_neg (show ¬ lt (psi r s z) w = true from fun ht => he (hh.trans_lt ht))]
        rfl

theorem cut (hc : cof y = .omega) (ho : isOT y = true)
    (hh : (split y w).2 ≠ z) (hn : 1 ≤ n) :
    (split (fs y (natT n)) w).1 = (split y w).1 ∧ (split (fs y (natT n)) w).2 ≠ z := by
  have hf := split_app w y
  have hg := split_fst_ge w y
  have ht := (split_snd_head w y).resolve_left hh
  generalize he : split y w = pr at hh hf hg ht ⊢
  obtain ⟨p,u⟩ := pr
  simp only at hh hf hg ht ⊢
  have hu : cof u = .omega := by rw [← cof_app p hh,hf,hc]
  have hl := (Normal.omega_ot (isOT_app_right (by rw [hf];exact ho : isOT (app p u) = true)) hu n).2
  have hv : fs u (natT n) ≠ z := by
    cases n with
    | zero => omega
    | succ n => exact Normal.omega_pos hu n
  rw [← hf,fs_app _ hh,split_app_of hg (.inr ((head_le_of_lt hl).trans_lt ht))]
  exact ⟨rfl,hv⟩

theorem trig (hc : cof y = .omega) (ho : isOT (psi s y z) = true)
    (hb : b < y) (ha : Om a < psi s y z) (hf : b < fs y (natT 1))
    (hh : (split y (Om (succ s))).2 ≠ z ∨ (split (fs y (natT 1)) (Om (succ s))).2 = z)
    (hn : 1 ≤ n) :
    cof (spArg a b (psi s y z)) = .omega ∧
    fs (spArg a b (psi s y z)) (natT n) = spArg a b (fs (psi s y z) (natT n)) := by
  have ht := Normal.omega_psi s hc n
  have hu := (Normal.omega_ot ho ht.1 n).1
  have hy : y ≠ z := by rintro rfl;contradiction
  have hl := hf.trans_le ((Nested.increasing hc).monotone hn)
  have hv := (lt_of_le_of_lt (z_le _) hl).ne'
  rw [ht.2] at hu ⊢
  have h₁ : lt b y = true ∧ lt (psi a z z) (psi s y z) = true := ⟨hb,ha⟩
  have h₂ : lt b (fs y (natT n)) = true ∧ lt (psi a z z) (psi s (fs y (natT n)) z) = true :=
    ⟨hl,by rw [← trig_cond hy hv]; exact ha⟩
  rw [spArg_cons,spArg_cons]
  change cof (step a b s y z) = .omega ∧ fs (step a b s y z) _ = step a b s _ z
  unfold step
  rw [if_pos h₁,if_pos h₂,H_eq ho,H_eq hu]
  unfold Om at hh
  by_cases he : (split y (psi (succ s) z z)).2 = z
  · have he' := high hc (hh.resolve_left (not_not.mpr he)) hn
    have h₃ := split_app (psi (succ s) z z) y
    have h₄ := split_app (psi (succ s) z z) (fs y (natT n))
    rw [he,app_z_right] at h₃
    rw [he',app_z_right] at h₄
    simp [he,he',h₃,h₄,hc]
  obtain ⟨he',hf'⟩ := cut hc (isOT_arg ho) he hn
  rw [if_neg he,if_neg hf',he',cof_app _ (by simp),fs_app _ (by simp),ht.2]
  exact ⟨ht.1,rfl⟩

#print axioms trig
#print axioms high
end Ytosk.Inverse.Horizontal
