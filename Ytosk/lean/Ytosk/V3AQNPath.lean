/-
**qn (t = 2): the components of `s′ = v_N(q)` from the standard form of the ancestors of `r` (agent QN, 2026-11-15).**

Case qn: `x` the last column, `r = P_2(x)`, `q = P_0(x) ≠ r`, `CL M r = Lc ++ [q]`, `V = v(r)`, `B = t2B V ρ Lc`,
`s′ = qnS = V + ω^S`.
- `v_M(q) = V + ω^(S+1)` (`qn_vq_eq`), `o_M(q) = Ω_{v(q)}`, `o_M(r) = ψ_V(B + Ω_{v(q)})` (`leaf_M_side`).
- An ancestor of the last column is the last counted child of its parent (`cl_last_of_anc`). A rewriting frame above it
  passes the argument on unchanged when all its summands are high (`frame_up`), so every level `u` of `r` is `v(k)` for a
  column `k` with `o(k) = ψ_u(B + Ω_{v(q)})` (`path_arg`).
- `o(k)` is in standard form, so the components of `v_M(q)` at `u` are below `B + Ω_{v(q)}` (`qn_levels_lt`).
- The components of `ω^S` are components of `ω^(S+1)` up to `+1` (`V3AQNTerm`), so they are below `B + Ω_{v(q)}` too
  (`qn_omega_comp_lt`): each is at most `B`, or at most `Ω_{s′}` (when `B = 0`), or of the form `B + g′` (`qn_cases`).

Results:
- `t2VRAQNDom_nil`: `T2VRAQNDom` holds when `Lc = []`.
- `t2VRAQNDom_of_corner`: `T2VRAQNDom` from the residual `QNCornerV` (the components `B + g′`, `B ≠ 0`).
- `t2SeedQNDomF_of_res`: `T2SeedQNDomF` from the residuals `QNCornerF` (the components `B + g′` at the cuts at or above a
  level of `r`) and `QNLowF` (the cuts not at or above a level of `r`, components not below `Ω_{v(q)}`).

The residuals are false in general, and so are `T2VRAQNDom` (for `Lc ≠ []`) and `T2SeedQNDomF`: they fail at the standard
matrices of `V3AQNCexQN.lean` (`CexV.not_t2VRAQNDom`, `CexF.not_t2SeedQNDomF`; the residuals by measurement,
`agents/…/qn-dom-f/graft3.py`). What holds for every `Lc` is the weak form of `V3AQNWeak.lean`.
-/
import Ytosk.V3SibMerge
import Ytosk.V3AQNTerm

namespace Ytosk.AQN
open T Classical V3Main V3Main.SeedPF WfExQ1 WfExQ2

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- **An ancestor of the last column is the last counted child of its parent.** -/
theorem cl_last_of_anc {M : Mat} {x k c : Nat} {Lc R : List Nat} (hx : x + 1 = M.length)
    (hcl : CL M k = Lc ++ c :: R) (hA : Anc0 M c x) : R = [] := by
  have hcmem : c ∈ CL M k := by rw [hcl]; simp
  have hpar : par M 0 c = some k := (mem_children_iff.mp (cl_mem_children hcmem)).2
  have hp : (CL M k).Pairwise (· < ·) := by
    unfold CL; exact List.Pairwise.filter _ (children_sorted M k)
  rw [hcl] at hp
  cases R with
  | nil => rfl
  | cons d R' =>
    exfalso
    have hd : d ∈ CL M k := by rw [hcl]; simp
    have hle := children_le_of_anc_last hA hx hpar d (cl_mem_children hd)
    have hlt : c < d := by
      have h1 := (List.pairwise_append.mp hp).2.1
      exact (List.pairwise_cons.mp h1).1 d (by simp)
    omega

/-- **One rewriting frame above an ancestor of the last column passes the argument on**: if `o(c) = ψ_{v(c)}(y)` with
every summand of `y` at least `Ω_{v(c)+1}` and the frame `(k, c)` rewrites, then `o(k) = ψ_{v(k)}(y)` and the summands
of `y` are at least `Ω_{v(k)+1}`. -/
theorem frame_up {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {x : Nat} (hx : x + 1 = M.length)
    {k c : Nat} {Lc R : List Nat} {s y : T} (hcl : CL M k = Lc ++ c :: R) (hA : Anc0 M c x)
    (hsy : ρ.o c = psi s y z)
    (ht : lt (spArg (ρ.v k) z (sumN (Lc.map ρ.o))) y = true ∧ lt (psi (ρ.v k) z z) (psi s y z) = true)
    (hsv : s = ρ.v c) (hhigh : ∀ g ∈ summands y, ¬ g < psi (succ s) z z) :
    k < M.length ∧ Anc0 M k x ∧ ρ.o k = psi (ρ.v k) y z ∧
      (∀ g ∈ summands y, ¬ g < psi (succ (ρ.v k)) z z) := by
  have hcmem : c ∈ CL M k := by rw [hcl]; simp
  have hck := cl_mem_children hcmem
  have hpar : par M 0 c = some k := (mem_children_iff.mp hck).2
  have hcM : c < M.length := (mem_children_iff.mp hck).1
  have hkc : k < c := par_lt M 0 c k hpar
  have hkM : k < M.length := by omega
  have hR := cl_last_of_anc hx hcl hA
  subst hR
  obtain ⟨hs, hp⟩ := cl_vals hC hG hkM
  have hok := o_last_form hC hkM (hG.ot_v k hkM) hcl (fun c hc => hs _ (List.mem_map_of_mem hc)) hp hsy
  have hsot : isOT s = true := by rw [hsv]; exact hG.ot_v c hcM
  unfold step at hok
  rw [if_pos ht, H_of_high hsot hhigh] at hok
  refine ⟨hkM, (Anc0.step hpar (Anc0.refl k)).trans hA, hok, fun g hg hlt => hhigh g hg ?_⟩
  have hks : ρ.v k ≤ s := by
    rcases psi_lt_psi_z_iff.mp ht.2 with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  rcases (le_iff _ _).mp hks with h | h
  · exact lt_trans hlt (psi_lt_psi_z_iff.mpr (Or.inl (lt_of_le_of_lt (succ_le_of_lt h) (lt_succ_self s))))
  · rw [← h]; exact hlt

/-- **Every path level of an ancestor `c` of the last column** whose value is `ψ_{v(c)}(Y)` with high summands is
`v(k)` for a column `k` with `o(k) = ψ_{v(k)}(Y)`. -/
theorem path_arg {M : Mat} {ρ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ) {x : Nat} (hx : x + 1 = M.length)
    {Y : T} : ∀ {c : Nat} {u : T}, PathLvAll M ρ c u → Anc0 M c x → ρ.o c = psi (ρ.v c) Y z →
      (∀ g ∈ summands Y, ¬ g < psi (succ (ρ.v c)) z z) →
      ∃ k, k < M.length ∧ u = ρ.v k ∧ ρ.o k = psi (ρ.v k) Y z := by
  intro c u h
  induction h with
  | top hcl hsy ht =>
    intro hA hoc hhigh
    rw [hoc] at hsy
    injection hsy with hs hy _
    subst hs; subst hy
    obtain ⟨hkM, _, hok, _⟩ := frame_up hC hG hx hcl hA hoc ht rfl hhigh
    exact ⟨_, hkM, rfl, hok⟩
  | step hcl hsy ht _ ih =>
    intro hA hoc hhigh
    rw [hoc] at hsy
    injection hsy with hs hy _
    subst hs; subst hy
    obtain ⟨hkM, hAk, hok, hhk⟩ := frame_up hC hG hx hcl hA hoc ht rfl hhigh
    exact ih hAk hok hhk

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r)
include hM hS I hlen hr hq hqr

/-- **`v_M(q) = V + ω^(S+1)`** where `s′ = V + ω^S` (`x` is the last bump child of `q`, with bump term `1`; as in
`qn_vqlt`). -/
theorem qn_vq_eq :
    isOT (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))) = true ∧
    ρ.v q = add (ρ.v r)
      (omega (succ (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map (bumpTerm M ρ q))))) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 q r hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨Txb, _, _, _, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at Txb
  have hxq : r + L ∈ children M q := mem_children_iff.mpr ⟨by omega, hq⟩
  have he2q : entry M 2 q = 1 := I.be q (r + L) hxq Txb
  have he1q : entry M 1 (r + L) = entry M 1 q :=
    e1_of_col (show col M (r + L) = (entry M 0 q + 1, entry M 1 q, 1) from Txb)
  have h1lt := (par2_facts I.z2 (show r + L < M.length by omega) hr).2
  have hp1q : par M 1 q = some r := par1_of_child hpq (by omega)
  have hsplit := split_last_max _ _ (children_sorted M q) hxq
    (fun d hd => by have := (mem_children hd).2; omega)
  set Lq := (children M q).filter (fun d => decide (d < r + L)) with hLqd
  have hbx : bumpTerm M ρ q (r + L) = one := by
    unfold bumpTerm; rw [if_pos Txb, children_last (by omega)]; rfl
  have hqM : q < M.length := by omega
  have hv := (I.cons q hqM).2
  unfold vRhs at hv
  rw [if_neg (by omega), if_neg (by omega), hp1q, hsplit, List.map_append, List.map_singleton, hbx] at hv
  change ρ.v q = sf (add (ρ.v r) (omega (sumN (one :: (Lq.map (bumpTerm M ρ q) ++ [one]))))) at hv
  set S := sumN (one :: Lq.map (bumpTerm M ρ q)) with hSdef
  have hOT : ∀ t ∈ one :: Lq.map (bumpTerm M ρ q), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht
      exact isOT_bumpTerm I.good q d
  have hSot : isOT S = true := isOT_sumN _ hOT
  have hS1 : sumN (one :: (Lq.map (bumpTerm M ρ q) ++ [one])) = sf (add S one) := by
    simp only [hSdef, sumN, List.foldl_cons, List.foldl_append, List.foldl_nil]
  rw [hS1] at hv
  have hA1 : isOT (add S one) = true := isOT_add hSot rfl
  rw [sf_ot hA1] at hv
  have hVot : isOT (ρ.v r) = true := I.good.ot_v r (by omega)
  have hW : isOT (add (ρ.v r) (omega (add S one))) = true := isOT_add hVot (isOT_omega hA1)
  rw [sf_ot hW, add_one_eq_succ hSot] at hv
  exact ⟨hSot, hv⟩

variable {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hCL

/-- **The components of `v_M(q)` at the levels of `r` are below the argument `B + Ω_{v(q)}` of `o(r)`** (qn): each
level `u` of `r` is `v(k)` with `o(k) = ψ_u(B + Ω_{v(q)})` in standard form. -/
theorem qn_levels_lt :
    ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true → ∀ h ∈ comps u (ρ.v q),
      h < app (t2B (ρ.v r) ρ Lc) (psi (ρ.v q) z z) := by
  obtain ⟨hX, hJ⟩ := sInvXJ_std hM hS
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 q r hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hqM : q < M.length := by omega
  have hq' : par M 0 (r + L) = some (r + (q - r)) := by rw [show r + (q - r) = q by omega]; exact hq
  have hpq' : par M 0 (r + (q - r)) = some r := by rw [show r + (q - r) = q by omega]; exact hpq
  obtain ⟨_, _, _, TCLq, _⟩ := t2_qn_struct hX hJ hlen hr hq' (by omega) hpq'
  rw [show r + (q - r) = q by omega] at TCLq
  have hoq : ρ.o q = psi (ρ.v q) z z := by
    rw [o_cl_eq I.cons I.good hqM, TCLq]; rfl
  obtain ⟨hBge, hBot, hor⟩ := leaf_M_side I hrM hCL hoq
  have hVq : ρ.v r < ρ.v q := lt_trans (qnS_gt M ρ r L q) (qn_vqlt hM hS I hlen hr hq hqr)
  have hΩ : psi (succ (ρ.v r)) z z ≤ psi (ρ.v q) z z := by
    rcases (le_iff _ _).mp (succ_le_of_lt hVq) with h | h
    · exact le_of_lt (psi_lt_psi_z_iff.mpr (Or.inl h))
    · rw [h]
  have hhigh : ∀ g ∈ summands (app (t2B (ρ.v r) ρ Lc) (psi (ρ.v q) z z)), ¬ g < psi (succ (ρ.v r)) z z := by
    intro g hg hlt
    rw [summands_app] at hg
    rcases List.mem_append.mp hg with hg | hg
    · exact absurd (lt_of_le_of_lt (le_trans hΩ (hBge g hg)) hlt) (lt_irrefl _)
    · simp [summands] at hg; rw [hg] at hlt
      exact absurd (lt_of_le_of_lt hΩ hlt) (lt_irrefl _)
  have hA : Anc0 M r (r + L) := anc0_of_par M 2 r (r + L) hr
  intro u hu huV h hh
  have hk : ∃ k, k < M.length ∧ u = ρ.v k ∧
      ρ.o k = psi (ρ.v k) (app (t2B (ρ.v r) ρ Lc) (psi (ρ.v q) z z)) z := by
    rcases hu with hu | hu
    · exact ⟨r, hrM, hu, hor⟩
    · exact path_arg I.cons I.good (by omega) hu hA hor hhigh
  obtain ⟨k, hkM, rfl, hok⟩ := hk
  have hot := I.good.ot_o k hkM
  rw [hok] at hot
  apply (isOT_psi_iff.mp hot).2.2.2.2
  rw [comps_app]
  apply List.mem_append_right
  have hnq : ¬ lt (ρ.v q) (ρ.v k) = true := fun hlt => huV (lt_trans hVq hlt)
  simp only [comps, if_neg hnq, List.append_nil, List.nil_append, List.mem_cons]
  exact Or.inr hh

/-- **The components of `ω^S` at the levels of `r` are below `B + Ω_{v(q)}`** (qn). -/
theorem qn_omega_comp_lt :
    ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true →
      ∀ g ∈ comps u (omega (sumN (one :: ((children M q).filter (fun d => decide (d < r + L))).map
        (bumpTerm M ρ q)))), g < app (t2B (ρ.v r) ρ Lc) (psi (ρ.v q) z z) := by
  intro u hu huV g hg
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  have key := qn_levels_lt hM hS I hlen hr hq hqr hCL u hu huV
  rcases comps_omega_succ hSot hg with h | h
  · exact key g (by rw [hvq]; exact comps_add_right u h _)
  · exact lt_trans (lt_succ_self g) (key (succ g) (by rw [hvq]; exact comps_add_right u h _))

end

/-- **A component `g` of `ω^S` below `B + Ω_{v(q)}`** (`v(q) = V + ω^(S+1)`) is at most `B`, or at most `Ω_{V+ω^S}`
(when `B = 0`), or of the form `B + g′` with `B ≠ 0`, `g′ ≠ 0`, `g′ < Ω_{v(q)}`. -/
theorem qn_cases {V S B vq g u : T} (hSot : isOT S = true) (hvq : vq = add V (omega (succ S)))
    (hg : g ∈ comps u (omega S)) (hlt : g < app B (psi vq z z)) :
    g ≤ B ∨ g ≤ psi (add V (omega S)) z z ∨
      (B ≠ z ∧ ∃ g', g' ≠ z ∧ g' < psi vq z z ∧ g = app B g') := by
  rcases lt_app_cases B hlt with h | ⟨g', rfl, hg'⟩
  · exact Or.inl h
  · by_cases hB : B = z
    · subst hB
      right; left
      simp only [app_z] at hg ⊢
      exact le_Om_of_size hSot (size_comps hg) (by rw [← hvq]; exact le_of_lt hg')
    · by_cases hg0 : g' = z
      · subst hg0; left; rw [app_z_right]
      · exact Or.inr (Or.inr ⟨hB, g', hg0, hg', rfl⟩)

/-! ## The residuals -/

/-- **Residual (qn, the levels of `r`)**: `T2VRAQNDom` for the components of `s′` of the form `B + g′`, where
`B ≠ 0` is the state before `q`, `g′ ≠ 0` and `g′ < Ω_{v(q)}`. (Every other component is proved.) -/
def QNCornerV (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  t2B (ρ.v r) ρ Lc ≠ z → ∀ u, LevAt M ρ r u → ¬ lt (ρ.v r) u = true →
    ∀ g', g' ≠ z → g' < psi (ρ.v q) z z → app (t2B (ρ.v r) ρ Lc) g' ∈ comps u (qnS M ρ r L q) →
      app (t2B (ρ.v r) ρ Lc) g' ≤ psi (qnS M ρ r L q) z z ∨
        ∃ d ∈ comps u (ρ.v r), app (t2B (ρ.v r) ρ Lc) g' ≤ d

/-- **Residual (qn, the cuts at or above a level of `r`)**: `T2SeedQNDomF` for the components of `s′` of the form
`B + g′` (`B ≠ 0`, `g′ ≠ 0`, `g′ < Ω_{v(q)}`). -/
def QNCornerF (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  t2B (ρ.v r) ρ Lc ≠ z → ∀ u, ¬ lt (ρ.v r) u = true → ∀ u0, LevAt M ρ r u0 → u0 ≤ u →
    ∀ g', g' ≠ z → g' < psi (ρ.v q) z z → app (t2B (ρ.v r) ρ Lc) g' ∈ comps u (qnS M ρ r L q) →
      app (t2B (ρ.v r) ρ Lc) g' ≤ psi (qnS M ρ r L q) z z ∨
        (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), app (t2B (ρ.v r) ρ Lc) g' ≤ d) ∨
        ∃ d ∈ comps u (ρ.v r), app (t2B (ρ.v r) ρ Lc) g' ≤ d

/-- **Residual (qn, the cuts not at or above a level of `r`)**: `T2SeedQNDomF` at the cuts `u ≤ V` that are not at or
above any level of `r`, for the components of `s′` that are not below `Ω_{v(q)}`. -/
def QNLowF (M : Mat) (ρ : Valn) (r L q : Nat) (Lc : List Nat) : Prop :=
  Lc ≠ [] → ∀ u, ¬ lt (ρ.v r) u = true → (∀ u0, LevAt M ρ r u0 → ¬ u0 ≤ u) →
    ∀ g ∈ comps u (qnS M ρ r L q), ¬ g ≤ psi (ρ.v q) z z →
      g ≤ t2B (ρ.v r) ρ Lc ∨ (∃ d ∈ comps u (t2B (ρ.v r) ρ Lc), g ≤ d) ∨ ∃ d ∈ comps u (ρ.v r), g ≤ d

/-! ## The targets from the residuals -/

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
  {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
  (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) {Lc : List Nat} (hCL : CL M r = Lc ++ [q])
include hM hS I hlen hr hq hqr hCL

/-- **`T2VRAQNDom` from the residual `QNCornerV`.** -/
theorem t2VRAQNDom_of_corner (hRes : QNCornerV M ρ r L q Lc) : T2VRAQNDom M ρ r L q Lc := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro u hu huV g hg
  have hg0 := hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with h | h
  · exact Or.inr (Or.inr ⟨g, h, le_refl _⟩)
  · have hlt := qn_omega_comp_lt hM hS I hlen hr hq hqr hCL u hu huV g h
    rcases qn_cases hSot hvq h hlt with h1 | h1 | ⟨hB, g', hg0', hg', rfl⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · rcases hRes hB u hu huV g' hg0' hg' hg0 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inr h2)

/-- **`T2SeedQNDomF` from the residuals `QNCornerF` and `QNLowF`.** -/
theorem t2SeedQNDomF_of_res (hCor : QNCornerF M ρ r L q Lc) (hLow : QNLowF M ρ r L q Lc) :
    T2SeedQNDomF M ρ r L q Lc := by
  obtain ⟨hSot, hvq⟩ := qn_vq_eq hM hS I hlen hr hq hqr
  intro hLc u huV g hg
  have hg0 := hg
  unfold qnS at hg
  rcases comps_add u _ _ g hg with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g, h, le_refl _⟩)))
  · by_cases hex : ∃ u0, LevAt M ρ r u0 ∧ u0 ≤ u
    · obtain ⟨u0, hu0, hle⟩ := hex
      have hu0V : ¬ lt (ρ.v r) u0 = true := fun hlt => huV (lt_of_lt_of_le hlt hle)
      have hlt := qn_omega_comp_lt hM hS I hlen hr hq hqr hCL u0 hu0 hu0V g (comps_mono hle h)
      rcases qn_cases hSot hvq h hlt with h1 | h1 | ⟨hB, g', hg0', hg', rfl⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · rcases hCor hB u huV u0 hu0 hle g' hg0' hg' hg0 with h2 | h2 | h2
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
    · by_cases hgq : g ≤ psi (ρ.v q) z z
      · exact Or.inr (Or.inr (Or.inl (le_Om_of_size hSot (size_comps h) (by rw [← hvq]; exact hgq))))
      · rcases hLow hLc u huV (fun u0 hu0 hle => hex ⟨u0, hu0, hle⟩) g hg0 hgq with h2 | h2 | h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

end

/-- **`T2VRAQNDom` holds when `q` is the only counted child of `r`** (`Lc = []`, `B = 0`). -/
theorem t2VRAQNDom_nil {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (hM : Std M) (hS : M ≠ SRO)
    (I : Inv3W M ρ rk) {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hCL : CL M r = [] ++ [q]) : T2VRAQNDom M ρ r L q [] :=
  t2VRAQNDom_of_corner hM hS I hlen hr hq hqr hCL (fun hB => absurd rfl hB)

/-! ## The forms of the top theorem -/

/-- **`hQNd` of `translation_order_res30`** from the residual `QNCornerV` at the steps with `Lc ≠ []`. -/
theorem hQNd_of_corner
    (hRes : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → Lc ≠ [] → QNCornerV M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc) := by
  intro M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL
  by_cases hLc : Lc = []
  · subst hLc
    exact t2VRAQNDom_nil C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL
  · exact t2VRAQNDom_of_corner C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL
      (hRes M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL hLc)

/-- **The field `qnDomF` of `SeedVFResV3R21`** (in `hVF21` of `translation_order_res30`) from the residuals
`QNCornerF` and `QNLowF`. -/
theorem qnDomF_of_res
    (hCor : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNCornerF M ρ r L q Lc))
    (hLow : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → QNLowF M ρ r L q Lc)) :
    T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc) :=
  fun M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL =>
    t2SeedQNDomF_of_res C.std C.ne (coreW C.S C.I) hlen hr hq hqr hCL
      (hCor M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL) (hLow M ρ rk C hz h2 r L q hlen hr hq hqr Lc hCL)

open WfAbsW WfT2X G in
/-- **`hVF21` of `translation_order_res30`** from its other two fields and the field `qnDomF`. -/
theorem hVF21_of_fields
    (hPF : T2AtV3 (fun M ρ => SeedPFResV3R19 M ρ))
    (hQNF : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2SeedQNDomF M ρ r L q Lc))
    (hC2r : T2AtV3 (fun M ρ => ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k →
      SeedFr QVF M r L r)) :
    T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ) :=
  fun M ρ rk C hz h2 => ⟨hPF M ρ rk C hz h2, hQNF M ρ rk C hz h2, hC2r M ρ rk C hz h2⟩

#print axioms qn_levels_lt
#print axioms t2VRAQNDom_nil
#print axioms t2VRAQNDom_of_corner
#print axioms t2SeedQNDomF_of_res
#print axioms hQNd_of_corner
#print axioms qnDomF_of_res
#print axioms hVF21_of_fields

end Ytosk.AQN
