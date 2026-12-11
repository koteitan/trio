/-
**The chain down to the first frame that does not rewrite** (2026-12-11).

`C1ArgChY3` (`V3C1ArgY3.lean`) asks, at a rewriting frame `(c, b)`, for the shape of the arguments of `b` relative to
`Ω_{v(b)+1}` (`lo`: the same high part and both low parts nonzero; `hi`: both high).  Here the chain goes on at every
rewriting frame and ends at the first frame `(c, b)` that does not rewrite in `M` (`nn`), where it asks that
`v_T(b) = v_M(b)`, or `c` is the row-1 parent of `b`, or row 2 of `b` is `0` and `v_M(k) ≤ v_M(c)` if `b` upgrades to
`k` (the first alternative added later on 2026-12-11; it gives the level at once).  Then `c = P_1(b)` or
`v_M(b) ≤ v_M(c)` (`lev_of_field`: without an upgrade `v(b) = v(P_1 b) + 1` with `v(P_1 b) < v(c)` by
`v_par1_lt_par0`; with one `v(b) = v(k)` by `v_upg_eq`), so `o(b)` is at least `Ω_{v(c)+1}` in `T` exactly when in
`M` (`v_par1_lt` in `T`, `PV2.le`).  The shapes are then proved from below (`argY3_of_Z`): at `nn` the argument of `c` is
`B + o(b)` in `T` and `M` with the same state `B` (`shape_add_low`, `shape_add_high`); at a rewriting frame it is
`H(s, arg(b))` with `s = v(b)`, which is high if `v(c) < s` (`shape_H_above`) and has the shape of `arg(b)` if
`v(c) = s` (`shape_H_eq`).  At a rewriting frame with both arguments high, `B < arg_T(b)` is proved when there are no
earlier counted children (`B = 0`, and `CL_T(b) = CL_M(b) ≠ []`) and stays a field otherwise.  At `nn` with
`arg_T(b) = 0`, `v_T(b) ⊴ v_M(b)` is proved when `b` upgrades to `q = P_0(x)`: then `v(b) = v(q)` in `T` and `M`
(`v_upg_eq`, `upg_take`) and `v_T(q) ◁ v_M(q)` (`qn_drop_v_noupg`); it stays a field otherwise.  `C1ArgChZ`: top theorems
`translation_order_res82`, `translation_surj_res92`.
-/
import Ytosk.V3C1ArgY3

namespace Ytosk.ACpF
open T Classical WfExQ1 WfExQ2 WfT2X WfAbsW G V3Main V3Main.SeedPF

/-- **The shape of two arguments relative to `θ`**: both high, or the same high part and both low parts nonzero. -/
def ShapeOK (θ y' y : T) : Prop :=
  ((∀ g ∈ summands y', ¬ g < θ) ∧ (∀ g ∈ summands y, ¬ g < θ)) ∨
  ((split y' θ).1 = (split y θ).1 ∧ (split y' θ).2 ≠ z ∧ (split y θ).2 ≠ z)

/-- **The chain down to the first frame that does not rewrite in `M`.** -/
inductive ArgChZ (N M : Mat) (τ ρ : Valn) (q : Nat) : Nat → Prop
  | nil {c : Nat} : CL M c = [] → ArgChZ N M τ ρ q c
  | nn {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      (argT N τ b = z → upg M b = some q ∨ LhdE (τ.v b) (ρ.v b)) →
      ¬ ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (τ.v b = ρ.v b ∨ par M 1 b = some c ∨ (entry M 2 b = 0 ∧ ∀ k, upg M b = some k → ρ.v k ≤ ρ.v c)) →
      ArgChZ N M τ ρ q c
  | tt {c b : Nat} {pre : List Nat} : CL M c = pre ++ [b] →
      ChTrig (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) →
      (pre ≠ [] → (∀ g ∈ summands (argT N τ b), ¬ g < psi (succ (ρ.v b)) z z) →
        (∀ g ∈ summands (argT M ρ b), ¬ g < psi (succ (ρ.v b)) z z) →
        lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT N τ b) = true) →
      ArgChZ N M τ ρ q b → ArgChZ N M τ ρ q c

/-! ## The shapes of the steps -/

theorem psi_ne_z' (s y : T) : psi s y z ≠ z := by intro h; cases h

/-- `B + t′` and `B + t` with `t′`, `t` below `θ`: the high part is that of `B`, the low parts end with `t′`, `t`. -/
theorem shape_add_low {θ B s' y' s y : T} (h' : psi s' y' z < θ) (h : psi s y z < θ) :
    ShapeOK θ (add B (psi s' y' z)) (add B (psi s y z)) := by
  obtain ⟨P', X', hB', hX', he'⟩ := add_prefix s' y' B
  obtain ⟨P, X, hB, hX, he⟩ := add_prefix s y B
  rw [he', he]
  right
  rw [Ytosk.split_app_low (θ := θ) (P := P') (R := psi s' y' z) (Or.inr (by simpa [head] using h')),
    Ytosk.split_app_low (θ := θ) (P := P) (R := psi s y z) (Or.inr (by simpa [head] using h))]
  refine ⟨?_, fun e => psi_ne_z' s' y' (app_eq_z e).2, fun e => psi_ne_z' s y (app_eq_z e).2⟩
  have f1 : (split B θ).1 = (split P' θ).1 := by
    rw [hB']; rw [Ytosk.split_app_low (θ := θ) (P := P') (R := X')
      (Or.inr (lt_of_le_of_lt (head_le_self X') (lt_trans hX' h')))]
  have f2 : (split B θ).1 = (split P θ).1 := by
    rw [hB]; rw [Ytosk.split_app_low (θ := θ) (P := P) (R := X)
      (Or.inr (lt_of_le_of_lt (head_le_self X) (lt_trans hX h)))]
  show (split P' θ).1 = (split P θ).1
  rw [← f1, ← f2]

/-- `B + t′` and `B + t` with `t′`, `t` at least `θ` are high. -/
theorem shape_add_high {θ B s' y' s y : T} (h' : ¬ psi s' y' z < θ) (h : ¬ psi s y z < θ) :
    ShapeOK θ (add B (psi s' y' z)) (add B (psi s y z)) := by
  left
  exact ⟨fun g hg hlt => h' (lt_of_le_of_lt (add_summands_ge B g hg) hlt),
    fun g hg hlt => h (lt_of_le_of_lt (add_summands_ge B g hg) hlt)⟩

/-- The summands of `H s y` are at least `Ω_{V+1}` when `V < s`. -/
theorem H_high_above {V s y : T} (hot : isOT (psi s y z) = true) (hVs : V < s) :
    ∀ g ∈ summands (H s y), ¬ g < psi (succ V) z z := by
  have hθ : psi (succ V) z z < psi (succ s) z z :=
    psi_lt_psi_z_iff.mpr (Or.inl (lt_of_le_of_lt (succ_le_of_lt hVs) (lt_succ_self s)))
  rw [H_eq hot]
  intro g hg hlt
  rw [summands_app] at hg
  rcases List.mem_append.mp hg with hg | hg
  · exact split_fst_ge (psi (succ s) z z) y g hg (lt_trans hlt hθ)
  · split at hg
    · simp [summands] at hg
    · simp only [summands, List.mem_singleton] at hg
      subst hg
      rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
      · exact absurd (lt_succ_iff.mp h) (not_le.mpr hVs)
      · exact not_lt_z _ h

theorem shape_H_above {V s y' y : T} (hot' : isOT (psi s y' z) = true) (hot : isOT (psi s y z) = true)
    (hVs : V < s) : ShapeOK (psi (succ V) z z) (H s y') (H s y) :=
  Or.inl ⟨H_high_above hot' hVs, H_high_above hot hVs⟩

/-- `H s y` when `y` is high is `y`. -/
theorem H_of_all_high {s y : T} (hot : isOT (psi s y z) = true)
    (hh : ∀ g ∈ summands y, ¬ g < psi (succ s) z z) : H s y = y := by
  rw [H_eq hot, if_pos (split_snd_z_of_ge hh), app_z_right]
  exact AC2.split_fst_eq_of_ge hh

/-- `H s y` when `y` has a low part is the high part followed by `ψ_s(y)`. -/
theorem split_H_low {s y : T} (hot : isOT (psi s y z) = true) (hlo : (split y (psi (succ s) z z)).2 ≠ z) :
    split (H s y) (psi (succ s) z z) = ((split y (psi (succ s) z z)).1, psi s y z) := by
  rw [H_eq hot, if_neg hlo]
  apply split_app_of (split_fst_ge _ y)
  right
  show psi s y z < psi (succ s) z z
  exact psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_self s))

theorem shape_H_eq {s y' y : T} (hot' : isOT (psi s y' z) = true) (hot : isOT (psi s y z) = true)
    (hS : ShapeOK (psi (succ s) z z) y' y) : ShapeOK (psi (succ s) z z) (H s y') (H s y) := by
  rcases hS with ⟨hh', hh⟩ | ⟨hhi, hlo', hlo⟩
  · left; rw [H_of_all_high hot' hh', H_of_all_high hot hh]; exact ⟨hh', hh⟩
  · right
    rw [split_H_low hot' hlo', split_H_low hot hlo]
    exact ⟨hhi, psi_ne_z' s y', psi_ne_z' s y⟩

/-- **`v(P_1 b) < v(P_0 b)` when the two parents differ** (the strict case of `v_par1_le_par0`). -/
theorem v_par1_lt_par0 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hC : Cons M ρ) (hG : Good3 M ρ)
    (hR : Rk M rk) {b c p : Nat} (hb : b < M.length) (h0 : par M 0 b = some c) (h1 : par M 1 b = some p)
    (hpc : p ≠ c) : ρ.v p < ρ.v c := by
  have hcb : c < b := par_lt M 0 b c h0
  rw [par1_find, ancL_eq h0, List.find?_cons] at h1
  by_cases hit : entry M 1 c < entry M 1 b
  · simp only [decide_eq_true hit] at h1
    cases h1; exact absurd rfl hpc
  · simp only [decide_eq_false hit] at h1
    exact v_find_lt hC hG hR c (by omega) _ p (by omega) h1

/-- **The level at the last frame**: `c = P_1(b)`, or `v(b) ≤ v(c)`, from the field of `nn`.  Without an upgrade
`v(b) = v(P_1 b) + 1` and `v(P_1 b) < v(c)` (`v_par1_lt_par0`); with an upgrade `v(b) = v(k)` (`v_upg_eq`). -/
theorem lev_of_field {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (I : Inv3W M ρ rk) {c b : Nat}
    (hb : b < M.length) (h0 : par M 0 b = some c)
    (h : par M 1 b = some c ∨ (entry M 2 b = 0 ∧ ∀ k, upg M b = some k → ρ.v k ≤ ρ.v c)) :
    par M 1 b = some c ∨ ρ.v b ≤ ρ.v c := by
  rcases h with h | ⟨he2, hk⟩
  · exact Or.inl h
  by_cases he1 : entry M 1 b = 0
  · right
    have : ρ.v b = z := by rw [(I.cons b hb).2]; unfold vRhs; rw [if_pos he1]
    rw [this]; exact z_le _
  have hbk : ∀ k, ∀ j ∈ children M k, col M j = bump M k → ∀ k' ∈ children M j, isOT (ρ.o k') = true :=
    fun k j _ _ k' hk' => I.good.ot_o k' (mem_children hk').2
  cases hu : upg M b with
  | some k =>
    right
    rw [v_upg_eq I.cons hb he1 he2 hu (vOpt_ot I.good hb) (hbk k)]
    exact hk k hu
  | none =>
    obtain ⟨p, hp⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero he1)
    by_cases hpc : p = c
    · left; rw [hp, hpc]
    · right
      have hpb : p < b := par_lt M 1 b p hp
      have hvb : ρ.v b = succ (ρ.v p) := by
        rw [(I.cons b hb).2]; unfold vRhs
        rw [if_neg he1, if_pos he2, hp, hu]
        have hpot := I.good.ot_v p (by omega)
        show sf (add (ρ.v p) one) = _
        rw [sf_ot (isOT_add hpot isOT_one), add_one_eq_succ hpot]
      rw [hvb]
      exact succ_le_of_lt (v_par1_lt_par0 I.cons I.good I.rank hb h0 hp hpc)

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS0 : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
  (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q]) (hun : upg M (r + L - 1) = none)
  {τ : Valn} (hτ : Cons (M.take (r + L)) τ) (hG' : Good3 (M.take (r + L)) τ)
  (hRk' : Rk (M.take (r + L)) rk) (hdrop : ∀ i, i < r + L → PO ρ τ i ∧ PV2 M ρ τ i)
include hM hS0 I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop

/-- **`ArgChY3` and the shape of the arguments, from `ArgChZ`** (case C1). -/
theorem argY3_of_Z :
    ∀ {c : Nat}, ArgChZ (M.take (r + L)) M τ ρ q c → r ≤ c → c < r + L → c ≠ q →
      ArgChY3 (M.take (r + L)) M τ ρ c ∧
        (CL M c ≠ [] → ShapeOK (psi (succ (ρ.v c)) z z) (argT (M.take (r + L)) τ c) (argT M ρ c)) := by
  have hx : r + L + 1 = M.length := hlen
  have hpq : par M 0 q = some r := par0_q_t2 hM hS0 I hlen hr hq hqr
  -- the frame of `c` in `T` and the facts on `b`
  have hframe : ∀ c b pre, r ≤ c → c < r + L → c ≠ q → CL M c = pre ++ [b] →
      CL (M.take (r + L)) c = pre ++ [b] ∧ τ.v c = ρ.v c ∧ r ≤ b ∧ b < r + L ∧ b ≠ q ∧
      argT (M.take (r + L)) τ c =
        step (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (τ.v b) (argT (M.take (r + L)) τ b) z ∧
      argT M ρ c = step (ρ.v c) (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (ρ.v b) (argT M ρ b) z := by
    intro c b pre hrc hc hcq hcl
    have hCLc : CL (M.take (r + L)) c = CL M c := by
      by_cases hcr : c = r
      · subst hcr; exact (cl_C hM hS0 I hlen hr hq hqr hncl hun).symm
      · exact cl_take_C hM hS0 I hlen hr hq hqr hc hcq hcr
    have hN : CL (M.take (r + L)) c = pre ++ [b] := by rw [hCLc, hcl]
    have hbM : b ∈ CL M c := by rw [hcl]; simp
    have hbc := cl_mem_children hbM
    have hpb := (mem_children_iff.mp hbc).2
    have hcb := (mem_children hbc).1
    have hbl := (mem_children hbc).2
    have hbx : b < r + L := by
      have hbx' : b ≠ r + L := by intro e; rw [e, hq] at hpb; cases hpb; exact hcq rfl
      omega
    have hbq : b ≠ q := by
      intro e
      rw [e, hpq] at hpb; cases hpb
      exact hncl ⟨pre, by rw [hcl, e]⟩
    obtain ⟨hvc, hpre, _⟩ := frame_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hc
      (L := pre) (c := b) (R := []) hN
    have hT := c1_arg_last_step hτ hG' hN
    rw [hvc, hpre] at hT
    exact ⟨hN, hvc, by omega, hbx, hbq, hT, c1_arg_last_step I.cons I.good hcl⟩
  intro c h
  induction h with
  | @nil c hM' => intro _ _ _; exact ⟨ArgChY3.nil hM', fun hne => absurd hM' hne⟩
  | @nn c b pre hM' hrelv0 hn hlevF =>
    intro hrc hc hcq
    obtain ⟨hN, hvc, _, hbx, _, hT, hMs⟩ := hframe c b pre hrc hc hcq hM'
    -- `v_T(b) ⊴ v_M(b)` when `arg_T(b) = 0`: an upgrade to `q` gives the relation at `q` (`qn_drop_v_noupg`)
    have hrelv : argT (M.take (r + L)) τ b = z → LhdE (τ.v b) (ρ.v b) := by
      intro h0
      rcases hrelv0 h0 with hu | h
      · have hb1 : b + 1 < r + L := by
          rcases Nat.lt_or_ge (b + 1) (r + L) with h' | h'
          · exact h'
          · have hb' : b = r + L - 1 := by omega
            rw [hb'] at hu; rw [hun] at hu; cases hu
        have hqx : q < r + L := par_lt M 0 _ _ hq
        have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
        have hqT : q < (M.take (r + L)).length := by rw [List.length_take]; omega
        have huT : upg (M.take (r + L)) b = some q := by rw [upg_take M hb1]; exact hu
        have hbM : b < M.length := by omega
        obtain ⟨he1, he2'⟩ := upg_e12 hu
        have he2 : entry M 2 b = 0 := by have := I.z2 b; omega
        have hvM : ρ.v b = ρ.v q :=
          v_upg_eq I.cons hbM he1 he2 hu (vOpt_ot I.good hbM)
            (fun j _ _ k' hk' => I.good.ot_o k' (mem_children hk').2)
        have hvT : τ.v b = τ.v q :=
          v_upg_eq hτ hbN (by rw [entry_take M 1 (by omega)]; exact he1)
            (by rw [entry_take M 2 (by omega)]; exact he2) huT (vOpt_ot hG' hbN)
            (fun j _ _ k' hk' => hG'.ot_o k' (mem_children hk').2)
        rw [hvM, hvT]
        exact qn_drop_v_noupg hM hS0 I hlen hr hq hqr hun τ hτ
      · exact h
    refine ⟨ArgChY3.nn hM' hrelv hn, fun _ => ?_⟩
    have hpb0 : par M 0 b = some c :=
      (mem_children_iff.mp (cl_mem_children (show b ∈ CL M c by rw [hM']; simp))).2
    have hlev : ρ.v c < τ.v b ↔ ρ.v c < ρ.v b := by
      rcases hlevF with hsame | hlevF
      · rw [hsame]
      have hlev0 := lev_of_field I (by omega) hpb0 hlevF
      constructor
      · intro h; exact lt_of_lt_of_le h (hdrop b hbx).2.le
      · intro h
        rcases hlev0 with hp | hle
        · have hpT : par (M.take (r + L)) 1 b = some c := by rw [par_take M 1 b hbx]; exact hp
          have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
          have he : entry (M.take (r + L)) 1 b ≠ 0 := by
            have := par1_entry_lt hpT; omega
          rw [← hvc]
          exact v_par1_lt hτ hG' hRk' _ b c (le_refl _) hbN he hpT
        · exact absurd hle (not_le.mpr h)
    have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
    have hbM' : b < M.length := by omega
    have hoT : τ.o b = psi (τ.v b) (argT (M.take (r + L)) τ b) z := o_cl_eq hτ hG' hbN
    have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq I.cons I.good hbM'
    obtain ⟨_, hpre, _⟩ := frame_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hc
      (L := pre) (c := b) (R := []) hN
    -- no rewrite in `T`: a rewriting frame of `T` is one of `M`
    have hnT : ¬ (lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true ∧
        lt (psi (ρ.v c) z z) (psi (τ.v b) (argT (M.take (r + L)) τ b) z) = true) := by
      intro htT
      rw [← hvc, ← hpre] at htT
      obtain ⟨_, _, _, y, hy, _, htM⟩ := frame_take_rw2 hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons
        I.good hτ hRk' hdrop (Lc := pre) (R := []) hN hoT htT
      rw [hoM] at hy
      injection hy with h1 h2
      rw [← h1, ← h2] at htM
      exact hn htM
    have hn' : ¬ (lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT M ρ b) = true ∧
        lt (psi (ρ.v c) z z) (psi (ρ.v b) (argT M ρ b) z) = true) := hn
    rw [hT, hMs]
    unfold step
    rw [if_neg hnT, if_neg hn']
    by_cases hV : ρ.v c < ρ.v b
    · have hVT : ρ.v c < τ.v b := hlev.mpr hV
      apply shape_add_high
      · intro hlt
        rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
        · exact absurd (lt_succ_iff.mp h) (not_le.mpr hVT)
        · exact not_lt_z _ h
      · intro hlt
        rcases psi_lt_psi_z_iff.mp hlt with h | ⟨_, h⟩
        · exact absurd (lt_succ_iff.mp h) (not_le.mpr hV)
        · exact not_lt_z _ h
    · have hVT : ¬ ρ.v c < τ.v b := fun h => hV (hlev.mp h)
      apply shape_add_low
      · exact psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_iff.mpr (not_lt.mp hVT)))
      · exact psi_lt_psi_z_iff.mpr (Or.inl (lt_succ_iff.mpr (not_lt.mp hV)))
  | @tt c b pre hM' ht hhB _ ih =>
    intro hrc hc hcq
    obtain ⟨_, _, hrb, hbx, hbq, hT, hMs⟩ := hframe c b pre hrc hc hcq hM'
    obtain ⟨hY, hSb⟩ := ih hrb hbx hbq
    have hbM' : b < M.length := by omega
    have hbN : b < (M.take (r + L)).length := by rw [List.length_take]; omega
    have hyM : argT M ρ b ≠ z := ne_z_of_lt ht.1
    have hclb : CL M b ≠ [] := (AC2.argT_ne_zero_iff I.cons I.good hbM').mp hyM
    have hS := hSb hclb
    -- the trigger in `T`
    have hBT : lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true := by
      rcases hS with ⟨hh', hh⟩ | ⟨hhi, hlo', hlo⟩
      · by_cases hpre : pre = []
        · subst hpre
          have hbr : b ≠ r := by
            have := (mem_children (cl_mem_children (show b ∈ CL M c by rw [hM']; simp))).1; omega
          have hCLb : CL (M.take (r + L)) b = CL M b := cl_take_C hM hS0 I hlen hr hq hqr hbx hbq hbr
          have hyT : argT (M.take (r + L)) τ b ≠ z :=
            (AC2.argT_ne_zero_iff hτ hG' hbN).mpr (by rw [hCLb]; exact hclb)
          exact lt_z_of_ne' hyT
        · exact hhB hpre hh' hh
      · exact lo_state_lt hτ hG' I.cons I.good hM' ht hhi hlo' hlo
    have htT := trig_take_of_lt hM hS0 I hlen hr hq hqr hncl hun hτ hG' hRk' hdrop hrc hc hcq hM' ht hBT
    have hyT : argT (M.take (r + L)) τ b ≠ z := ne_z_of_lt hBT
    have hoT : τ.o b = psi (τ.v b) (argT (M.take (r + L)) τ b) z := o_cl_eq hτ hG' hbN
    have hoM : ρ.o b = psi (ρ.v b) (argT M ρ b) z := o_cl_eq I.cons I.good hbM'
    have hvb : τ.v b = ρ.v b :=
      new_rewrite_same_v2 hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hdrop hbx hoT hyT
    obtain ⟨hvc, hpre, _⟩ := frame_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good hτ hRk' hc
      (L := pre) (c := b) (R := []) (hframe c b pre hrc hc hcq hM').1
    have htT' : lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT (M.take (r + L)) τ b) = true ∧
        lt (psi (ρ.v c) z z) (psi (ρ.v b) (argT (M.take (r + L)) τ b) z) = true := by
      have := htT; rw [hvc, hpre, hvb] at this; exact this
    have ht' : lt (spArg (ρ.v c) z (sumN (pre.map ρ.o))) (argT M ρ b) = true ∧
        lt (psi (ρ.v c) z z) (psi (ρ.v b) (argT M ρ b) z) = true := ht
    have hotT : isOT (psi (ρ.v b) (argT (M.take (r + L)) τ b) z) = true := by
      rw [← hvb, ← hoT]; exact hG'.ot_o b hbN
    have hotM : isOT (psi (ρ.v b) (argT M ρ b) z) = true := by rw [← hoM]; exact I.good.ot_o b hbM'
    refine ⟨?_, fun _ => ?_⟩
    · rcases hS with ⟨hh', hh⟩ | ⟨hhi, hlo', hlo⟩
      · exact ArgChY3.hi hM' ht hBT hh' hh hY
      · exact ArgChY3.lo hM' ht hhi hlo' hlo
    · rw [hT, hMs, hvb]
      unfold step
      rw [if_pos htT', if_pos ht']
      rcases psi_lt_psi_z_iff.mp ht.2 with hVs | ⟨hVs, _⟩
      · exact shape_H_above hotT hotM hVs
      · rw [hVs]; exact shape_H_eq hotT hotM hS

end

/-- **Residual (t2, C1), about `M` and `M.take x`:** the chain down to the first frame that does not rewrite in `M`
exists at `r`. -/
def C1ArgChZ (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L, r + L + 1 = M.length → par M 2 (r + L) = some r →
    ∀ q, par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = none →
    ∀ τ, Cons (M.take (r + L)) τ → ArgChZ (M.take (r + L)) M τ ρ q r

/-- **`C1ArgChY3` from `C1ArgChZ`.** -/
theorem c1ArgChY3_of_Z {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) (h : C1ArgChZ M ρ) :
    C1ArgChY3 M ρ := by
  intro r L hlen hr q hq hqr hncl hun τ hτ
  have I := coreW C.S C.I
  have hrx : r < r + L := par_lt M 2 _ _ hr
  have hx : r + L + 1 = M.length := hlen
  obtain ⟨hC1, hR1, hG1, hd1⟩ := t2_drop_ctxV3 I (C.drop (by omega)) hx
  have hA := agree_of_cons hτ hC1 hR1
  have hG' : Good3 (M.take (r + L)) τ := good3_congr hG1 (agree_of_cons hC1 hτ hR1)
  have hdrop : ∀ i, i < r + L → PO ρ τ i ∧ PV2 M ρ τ i := by
    intro i hi
    have hiN : i < (M.take (r + L)).length := by rw [lenT hx]; exact hi
    exact po_pv2_of_eq (hA i hiN).1 (hA i hiN).2 (hd1 i hi)
  exact (argY3_of_Z C.std C.ne I hlen hr hq hqr hncl hun hτ hG' hR1 hdrop
    (h r L hlen hr q hq hqr hncl hun τ hτ) (le_refl r) hrx (Ne.symm hqr)).1

end Ytosk.ACpF

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G ACpF

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hC2PathR15 : T2AtV3 (fun M ρ => AC2.C2At AC2.C2ChainPathR15 M ρ))
    (hInL : T2AtV3 (fun M _ => T2CopyK ACpF.FDInWLow M))
    (hChZ : T2AtV3 (fun M ρ => ACpF.C1ArgChZ M ρ))
    (hLast2 : T2AtV3 (fun M ρ => ACpF.T2VRASeedCLast2 M ρ))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hKG3 : T2AtV3 (fun M _ => T2VRAK (fun V _ a Lv cv u => ACpV.KG3 V a Lv cv u) M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL hChZ hLast2 hCopy hKG3

/-- **The top theorem with `C1ArgChZ`** (2026-12-11): `translation_order_res81` with `C1ArgChY3` from `C1ArgChZ`
(`c1ArgChY3_of_Z`). -/
theorem translation_order_res82
    {A B : Mat} (hA : Std A) (hB : Std B) (hAS : A ≠ SRO)
    (hBE : B ≠ []) (hlt : TRIO.seqlex B A) :
    ∃ tA tB, Val A tA ∧ Val B tB ∧ isOT tA = true ∧ isOT tB = true ∧ tB < tA :=
  translation_order_res81 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY3_of_Z C (hChZ M ρ rk C hz h2)) hLast2 hCopy hKG3 hA hB hAS hBE hlt

theorem translation_surj_res92
    (hRC : ALbB.C1RuleCA) (hRB : ALbB.C1RuleBA) (hC2 : ALbB.BumpBase ALbB.SubC2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res91 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hC2PathR15 hInL
    (fun M ρ rk C hz h2 => c1ArgChY3_of_Z C (hChZ M ρ rk C hz h2)) hLast2 hCopy hKG3 hRC hRB hC2 hot hvN hlt

end
end Ytosk.V3Main.SeedPF

#print axioms Ytosk.V3Main.SeedPF.translation_order_res82
#print axioms Ytosk.V3Main.SeedPF.translation_surj_res92
