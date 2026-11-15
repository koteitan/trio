/-
**The monotone engine of `t = 0`: the values grow from `M.take x` to `M[n]`（2026-11-15、agents/…/t0-absorb/bump-mono）。**

`T = M.take x`（付値 `τ`）、`N = M[n]`（付値 `σ`）。`r` より前の呼び出し `(b, i)` で `valB τ b i ≤ valB σ b i` を、
順位についての帰納法で証明する。仮定: 順位 `R0` 以下の呼び出しで `N` の値が標準形（`hOT`）で `M` の値以下（`hUB`）、
`g` での基 `o_T(g) ≤ o_N(g)`（`hBase`、`r` が `g` の数える子のとき）。

場合分け（`DepX` に入らない呼び出しは `N` の値 = `M` の値 ≥ `T` の値）:
- `v`、上げ: `i` は `i + 1` に上げを持つ。`v(i) = v(i + 1)`（`v_upg_eq`、`T` と `N` の両方）。
- `v`、bump: `v(i) = v(P_1 i) + W(i)`、`W_T(i) ≤ W_N(i)` は `bumpW_prefix_le_full`。
- `o`、`v` が依存: 数える子がなく `o(i) = ψ_{v(i)}(0)`。
- `o`、最後の数える子 `c < r` が依存: 枠 `ψ_{v(i)}(step(B, o(c)))` は `T` と `N` で `B` が同じ。`T` で `c` の `v` が変わるなら
  `o_T(c)` は葉（`add_le_step`）、変わらないなら添字が同じ（`step_mono_child`）。
- `o`、`c = r`: `i = g`、基 `hBase`。
-/
import Ytosk.V3AT0AbsStrat

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW Ytosk.WfT2X

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A step is at least the state plus the child. -/
theorem add_le_step {v B s y : T} (hc : isOT (psi s y z) = true) :
    add B (psi s y z) ≤ step v B s y z := by
  unfold step
  by_cases ht : lt B y = true ∧ lt (psi v z z) (psi s y z) = true
  · rw [if_pos ht]; exact add_le_H hc ht.1
  · rw [if_neg ht]

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN

/-- **The monotone engine**: `valB τ b i ≤ valB σ b i` for the calls before `r` of rank at most `R0`. -/
theorem t0_mono_eng {g : Nat} (hg : par M 0 r = some g) {rk : Bool → Nat → Nat} (hRM : Rk M rk)
    {τ : Valn} (hC1 : Cons (M.take (r + L)) τ) (hGT : Good3 (M.take (r + L)) τ)
    (hRk1 : Rk (M.take (r + L)) rk)
    (hdrop : ∀ k, k < r + L → PO ρ τ k ∧ PV2 M ρ τ k)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hvalC : ∀ e, r ≤ e → e < r + L → τ.o e ≤ σ.o e)
    (hOTc : ∀ i, r ≤ i → i < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o i) = true)
    {R0 : Nat}
    (hOT : ∀ b j, j < r → rk b j ≤ R0 → isOT (valB σ b j) = true)
    (hUB : ∀ b j, j < r → rk b j ≤ R0 → valB σ b j ≤ valB ρ b j)
    (hBase : Counted M g r → rk true g ≤ R0 → τ.o g ≤ σ.o g) :
    ∀ b i, rk b i ≤ R0 → i < r → valB τ b i ≤ valB σ b i := by
  have hx : r + L + 1 = M.length := hlen
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
  have hiN : ∀ i, i < r → i < (TRIO.gexp M r L 0 0 n).length := fun i hi => by rw [hlN]; omega
  have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
  have hoff := chg_off (show r + L + 1 = M.length from hlen) hC hG hC1 hRk1
  have hcntT := hcnt_t1 hlen hR0 hZ2 hSD hZ1 hUAT
  have key : ∀ K, K ≤ R0 → ∀ b i, rk b i ≤ K → i < r → valB τ b i ≤ valB σ b i := by
    intro K
    induction K using Nat.strongRecOn with
    | _ K ih =>
      intro hKR b i hK hi
      replace ih := fun K' (hK' : K' < K) => ih K' hK' (le_trans (le_of_lt hK') hKR)
      have hiM : i < M.length := by omega
      have hiT : i < (M.take (r + L)).length := by rw [hlT]; omega
      obtain ⟨hRv, hRc, hRr⟩ := hRM i hiM
      have hOTo : ∀ j, j < (TRIO.gexp M r L 0 0 n).length → (j < r → rk true j ≤ R0) →
          isOT (σ.o j) = true := by
        intro j hj hjK
        rcases Nat.lt_or_ge j r with hjr | hjr
        · exact hOT true j hjr (hjK hjr)
        · exact hOTc j hjr hj
      by_cases hD : DepX M (r + L) b i
      swap
      · -- a call outside `D`: the value in `N` is the value in `M`
        cases b with
        | true =>
          show τ.o i ≤ σ.o i
          rw [(hoffD i hi).1 hD]; exact (hdrop i (by omega)).1.le
        | false =>
          show τ.v i ≤ σ.v i
          rw [(hoffD i hi).2 hD]; exact PV2.le (hdrop i (by omega)).2
      cases b with
      | false =>
        show τ.v i ≤ σ.v i
        obtain ⟨h1, hpnd, hcase⟩ := dv_shape hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (show i < r + L by omega) hD
        have hVot : isOT (vOpt ρ (par M 1 i)) = true := by
          cases hpp : par M 1 i with
          | none => rfl
          | some m => exact hG.ot_v m (by have := par_lt M 1 i m hpp; omega)
        have hVT : vOpt τ (par (M.take (r + L)) 1 i) = vOpt ρ (par M 1 i) :=
          vOpt_take hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1 (show i < r + L by omega)
        have hVN : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 i) = vOpt ρ (par M 1 i) := by
          rw [par1_pre0 hlen hL hp hn hi]
          cases hpp : par M 1 i with
          | none => rfl
          | some m =>
            have := par_lt M 1 i m hpp
            exact (hoffD m (by omega)).2 (hpnd m hpp)
        rcases hcase with ⟨h2, hu, hix, hdk⟩ | ⟨h2, Lb, Kb, j, k, hch, hjb, hchj, hdk, hKnd, hLnd⟩
        · -- `i` upgrades to `i + 1`
          have hkr : i + 1 < r := by
            rcases Nat.lt_or_ge (i + 1) r with h | h
            · exact h
            · exfalso
              have : i + 1 = r := by omega
              rw [this] at hdk
              exact not_depX_v_r hlen hL hp hR0 hZ2 hSD hZ1 hUAT hUAB he1 hdk
          have hkK : rk false (i + 1) < rk false i := (hRr h1).2.1 h2 (i + 1) hu
          have hIH : τ.v (i + 1) ≤ σ.v (i + 1) := ih _ (by omega) false (i + 1) (le_refl _) hkr
          have ekT : τ.v i = τ.v (i + 1) :=
            v_upg_eq hC1 hiT (by rw [entry_take M 1 (show i < r + L by omega)]; exact h1)
              (by rw [entry_take M 2 (show i < r + L by omega)]; exact h2)
              (by rw [upg_take M (show i + 1 < r + L by omega)]; exact hu)
              (by rw [hVT]; exact hVot)
              (fun j' _ _ k' hk' => hGT.ot_o k' (mem_children hk').2)
          have hkM : i + 1 < M.length := by omega
          obtain ⟨_, _, hRrk⟩ := hRM (i + 1) hkM
          have ekN : σ.v i = σ.v (i + 1) :=
            v_upg_eq hCN (hiN i hi) (by rw [entry_pre0 hlen hn 1 (by omega)]; exact h1)
              (by rw [entry_pre0 hlen hn 2 (by omega)]; exact h2)
              (by rw [upg_pre0 hlen hL hp hn (by omega)]; exact hu)
              (by rw [hVN]; exact hVot)
              (fun j' hj' hjb' k' hk' => by
                apply hOTo k' (mem_children hk').2
                intro hk'r
                have hjk := (mem_children hk').1
                have hjr : j' < r := by omega
                have hjM : j' ∈ children M (i + 1) := child_lt_r hlen hL hp hn hkr hj' hjr
                have hk'M : k' ∈ children M j' := child_lt_r hlen hL hp hn hjr hk' hk'r
                have hjb'' : col M j' = bump M (i + 1) := by
                  rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)] at hjb'
                  exact hjb'
                obtain ⟨m, _, _, hcol, _⟩ := upg_spec hu
                have h1k : entry M 1 (i + 1) ≠ 0 := by rw [e1_of_col hcol]; exact (upg_e12 hu).1
                have h2k : entry M 2 (i + 1) ≠ 0 := by rw [e2_of_col hcol]; omega
                have := (hRrk h1k).2.2 h2k j' hjM hjb'' k' hk'M
                omega)
          rw [ekT, ekN]; exact hIH
        · -- the bump type: `v(i) = v(P_1 i) + W(i)`
          have hmono : bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) τ i ≤ bumpW (TRIO.gexp M r L 0 0 n) σ i ∧
              isOT (bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) τ i) = true ∧
              isOT (bumpW (TRIO.gexp M r L 0 0 n) σ i) = true := by
            have hrkE : ∀ j' ∈ children (TRIO.gexp M r L 0 0 n) i, col (TRIO.gexp M r L 0 0 n) j' =
                bump (TRIO.gexp M r L 0 0 n) i → ∀ e ∈ children (TRIO.gexp M r L 0 0 n) j', e < r →
                rk true e < rk false i := by
              intro j' hj' hjb' e he her
              have hje := (mem_children he).1
              have hjr : j' < r := by omega
              have hjM : j' ∈ children M i := child_lt_r hlen hL hp hn hi hj' hjr
              have heM : e ∈ children M j' := child_lt_r hlen hL hp hn hjr he her
              have hjb'' : col M j' = bump M i := by
                rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)] at hjb'
                exact hjb'
              exact (hRr h1).2.2 h2 j' hjM hjb'' e heM
            apply bumpW_prefix_le_full (show i < r + L by omega)
            · intro j' hj' hjx hb e he hex
              by_cases her : e < r
              · have hrk := hrkE j' hj' hb e he her
                exact ih _ (by omega) true e (le_refl _) her
              · exact hvalC e (by omega) hex
            · intro j' hj' hjx hb e he hex
              exact hGT.ot_o e (by rw [hlT]; exact hex)
            · intro j' hj' hb e he
              apply hOTo e (mem_children he).2
              intro her
              have hrk := hrkE j' hj' hb e he her
              omega
          have htake : (TRIO.gexp M r L 0 0 n).take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
          rw [htake] at hmono
          have hix : i < r + L := by omega
          have evT : τ.v i = add (vOpt ρ (par M 1 i)) (bumpW (M.take (r + L)) τ i) := by
            have h := (hC1 i hiT).2
            unfold vRhs at h
            rw [entry_take M 1 hix, entry_take M 2 hix, if_neg h1, if_neg h2, hVT] at h
            change τ.v i = sf (add (vOpt ρ (par M 1 i)) (bumpW (M.take (r + L)) τ i)) at h
            rw [sf_ot (isOT_add hVot hmono.2.1)] at h
            exact h
          have evN : σ.v i = add (vOpt ρ (par M 1 i)) (bumpW (TRIO.gexp M r L 0 0 n) σ i) := by
            have h := (hCN i (hiN i hi)).2
            unfold vRhs at h
            rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2,
              hVN] at h
            change σ.v i = sf (add (vOpt ρ (par M 1 i)) (bumpW (TRIO.gexp M r L 0 0 n) σ i)) at h
            rw [sf_ot (isOT_add hVot hmono.2.2)] at h
            exact h
          rw [evT, evN]
          exact add_le_add_left _ hmono.1
      | true =>
        show τ.o i ≤ σ.o i
        -- the case of a dependent `v`: no counted child, `o(i) = ψ_{v(i)}(0)`
        have hcaseV : DepX M (r + L) false i → τ.o i ≤ σ.o i := by
          intro hv
          have hno : ∀ d ∈ children M i, ¬ Counted M i d := fun d hd =>
            uncnt_of_depv hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hv hd
          have hnoT : ∀ c ∈ children (M.take (r + L)) i, ¬ Counted (M.take (r + L)) i c := by
            intro c hc hcnt
            have hcM : c ∈ children M i := by
              rw [children_take, List.mem_filter] at hc; exact hc.1
            exact hno c hcM (hcntT i c (by omega) hc hcnt)
          have hclM : CL M i = [] := by
            unfold CL
            rw [List.filter_eq_nil_iff]
            intro c hc
            simpa using hno c hc
          have hτo : τ.o i = psi (τ.v i) z z := o_of_no_counted hC1 hiT (hGT.ot_v i hiT) hnoT
          have hσv : isOT (σ.v i) = true := hOT false i hi (by omega)
          have hσo : σ.o i = psi (σ.v i) z z :=
            o_N_noc' hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG hCN hi hclM hσv
          have hIH : τ.v i ≤ σ.v i := ih _ (by omega) false i (le_refl _) hi
          rw [hτo, hσo]
          exact psi_le_psi_z hIH
        cases hD with
        | leaf => omega
        | ov hv => exact hcaseV hv
        | @ochild _ c hc hcb hcu hdc =>
          have hcnt : Counted M i c := ⟨hcb, hcu⟩
          by_cases hvD : DepX M (r + L) false i
          · exact hcaseV hvD
          have hci := (mem_children hc).1
          by_cases hcr : r ≤ c
          · -- the base: `c = r`, `i = g`
            have hcr' : c = r := by
              by_contra hne
              by_cases hig : par M 0 r = some i
              · have := children_g_le hlen hL hp hig hc; omega
              · have := children_lt_r hlen hL hp hi hig hc; omega
            rw [hcr'] at hc hcnt
            have hig : par M 0 r = some i := (mem_children_iff.mp hc).2
            have hgi : g = i := Option.some.inj (hg.symm.trans hig)
            rw [← hgi] at hcnt hK ⊢
            exact hBase hcnt (by omega)
          · have hcr : c < r := by omega
            rcases hOS_t1 hx hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp i (by omega) (DepX.ochild hc hcb hcu hdc) with
              ⟨hv, _⟩ | ⟨_, Lp, c0, R, hch, _, _, hR, hLnd⟩
            · exact absurd hv hvD
            · have hcR : ∀ d ∈ R, ¬ Counted M i d := fun d h hd => by
                rcases hR d h with h' | h'
                · exact hd.1 h'
                · exact hd.2 h'
              have hcc0 : c = c0 := by
                have hc' := hc
                rw [hch] at hc'
                rcases List.mem_append.mp hc' with h | h
                · exact absurd hdc (hLnd c h hcnt)
                · rcases List.mem_cons.mp h with h | h
                  · exact h
                  · exact absurd hcnt (hcR c h)
              rw [← hcc0] at hch
              obtain ⟨hLs, hRs⟩ := sib_order (children_sorted M i) hch
              have hclM : CL M i = Lp.filter (fun d => decide (Counted M i d)) ++ [c] := by
                unfold CL
                rw [hch, List.filter_append, List.filter_cons, if_pos (by simpa using hcnt)]
                have : R.filter (fun d => decide (Counted M i d)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro d hd; simpa using hcR d hd
                rw [this]
              set Lc := Lp.filter (fun d => decide (Counted M i d)) with hLc
              have hb : par M 0 r = some i → col M r = bump M i := by
                intro hig
                have hri : r ∈ children M i := mem_children_iff.mpr ⟨by omega, hig⟩
                have hrR : r ∈ R := by
                  rw [hch] at hri
                  rcases List.mem_append.mp hri with h | h
                  · have := hLs r h; omega
                  · rcases List.mem_cons.mp h with h | h
                    · omega
                    · exact h
                by_contra hb
                exact hcR r hrR ⟨hb, by rw [not_topped_r hlen hL hp he2]; simp⟩
              have hclN : CL (TRIO.gexp M r L 0 0 n) i = Lc ++ [c] := by
                rw [cl_N_eq hlen hL hp hn hR0 hZ2 he2 hn2 hi hb, hclM]
              have hsame : ∀ d ∈ Lc, σ.o d = ρ.o d := fun d hd => by
                have hd' := List.mem_filter.mp hd
                have hdc : Counted M i d := by simpa using hd'.2
                have := hLs d hd'.1
                exact (hoffD d (by omega)).1 (hLnd d hd'.1 hdc)
              have hcK : rk true c < rk true i := hRc c hc hcb hcu
              have hIH : τ.o c ≤ σ.o c := ih _ (by omega) true c (le_refl _) hcr
              have hcM : c < M.length := by omega
              have hcN := hiN c hcr
              have hcT : c < (M.take (r + L)).length := by rw [hlT]; omega
              -- the counted children in `M.take x` are those of `M`
              have hchT : children (M.take (r + L)) i = children M i := by
                rw [children_take]
                apply List.filter_eq_self.mpr
                intro d hd
                have hdl := (mem_children hd).2
                have hdx : d ≠ r + L := by
                  intro h
                  rw [h] at hd
                  have := (mem_children_iff.mp hd).2
                  rw [hp] at this
                  have := Option.some.inj this
                  omega
                simp only [decide_eq_true_eq]; omega
              have hcntEq : ∀ d ∈ children M i, (Counted (M.take (r + L)) i d ↔ Counted M i d) := by
                intro d hd
                have hdl := (mem_children hd).2
                constructor
                · intro h
                  exact hcntT i d (by omega) (by rw [hchT]; exact hd) h
                · intro h
                  have hdr : d ≠ r := by
                    intro hdr
                    rw [hdr] at hd h
                    exact h.1 (hb (mem_children_iff.mp hd).2)
                  have hdx : d < r + L := by
                    rcases Nat.lt_or_ge d (r + L) with h' | h'
                    · exact h'
                    · exfalso
                      have hdd : d = r + L := by omega
                      rw [hdd] at hd
                      have := (mem_children_iff.mp hd).2
                      rw [hp] at this
                      have := Option.some.inj this
                      omega
                  have hxd : r + L ∉ children M d := by
                    intro hxd
                    have := (mem_children_iff.mp hxd).2
                    rw [hp] at this
                    exact hdr (Option.some.inj this).symm
                  exact cnt_take_of_M hx (show i < r + L by omega) hdx hxd h
              have hclT : CL (M.take (r + L)) i = Lc ++ [c] := by
                rw [← hclM]
                unfold CL
                rw [hchT]
                apply List.filter_congr
                intro d hd
                simp only [decide_eq_decide]
                exact hcntEq d hd
              have hcT' : c ∈ children (M.take (r + L)) i := by rw [hchT]; exact hc
              have hcntT' : Counted (M.take (r + L)) i c := (hcntEq c hc).mpr hcnt
              have hsameT : ∀ d ∈ Lc, τ.o d = ρ.o d := fun d hd => by
                have hd' := List.mem_filter.mp hd
                have hdM : d ∈ children M i := by rw [hch]; exact List.mem_append_left _ hd'.1
                exact o_same_before_cnt hx hR0 hZ2 hSD hZ1 hUAT hUAB hC hG hC1 hRk1
                  (by rw [hchT]; exact hdM) hcT' (hLs d hd'.1) hcntT'
              -- the subscripts at `i`
              have hvi : σ.v i = ρ.v i := (hoffD i hi).2 hvD
              have hvT : τ.v i = ρ.v i := by
                apply (hoff i (by omega)).2
                intro hCv
                exact ((chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (by omega)).2.1 c hcT' hcntT'
              -- the two frames
              obtain ⟨hsM, hpM⟩ := cl_vals hC hG hiM
              rw [hclM] at hsM hpM
              simp only [List.map_append, List.map_singleton] at hsM hpM
              obtain ⟨hsT, hpT⟩ := cl_vals hC1 hGT hiT
              rw [hclT] at hsT hpT
              simp only [List.map_append, List.map_singleton] at hsT hpT
              rw [List.map_congr_left hsameT] at hsT hpT
              have hσc : Single (σ.o c) := ⟨hOT true c hcr (by omega), o_psi_form hCN hcN⟩
              have hσcle : σ.o c ≤ ρ.o c := hUB true c hcr (by omega)
              have hsN : ∀ t ∈ Lc.map ρ.o ++ [σ.o c], Single t := by
                intro t ht
                rcases List.mem_append.mp ht with h | h
                · exact hsM t (List.mem_append_left _ h)
                · simp at h; rw [h]; exact hσc
              have hpN : (Lc.map ρ.o ++ [σ.o c]).Pairwise (fun a b => b ≤ a) := by
                have hp1 := List.pairwise_append.mp hpM
                refine List.pairwise_append.mpr ⟨hp1.1, by simp, fun a ha b hb => ?_⟩
                simp at hb; rw [hb]
                exact le_trans hσcle (hp1.2.2 a ha _ (by simp))
              set a := ρ.v i with ha
              set B := spArg a z (sumN (Lc.map ρ.o)) with hB
              obtain ⟨_, sT, yT, hτc⟩ := hsT (τ.o c) (by simp)
              obtain ⟨sN, yN, hσcf⟩ := hσc.2
              have hoT : τ.o i = psi a (step a B sT yT z) z := by
                rw [o_cl_eq hC1 hGT hiT, hclT, hvT]
                simp only [List.map_append, List.map_singleton]
                rw [List.map_congr_left hsameT, sumN_append_dec hsT hpT, sumN_singleton (hsT _ (by simp)),
                  spArg_app, hτc, spArg_single]
              have hoN : σ.o i = psi a (step a B sN yN z) z := by
                have hsCL : ∀ d ∈ CL (TRIO.gexp M r L 0 0 n) i, Single (σ.o d) := by
                  intro d hd
                  rw [hclN] at hd
                  rcases List.mem_append.mp hd with h | h
                  · rw [hsame d h]; exact hsM _ (List.mem_append_left _ (List.mem_map_of_mem h))
                  · simp at h; rw [h]; exact hσc
                have hpN0 : ((CL (TRIO.gexp M r L 0 0 n) i).map σ.o).Pairwise (fun a b => b ≤ a) := by
                  rw [hclN]; simp only [List.map_append, List.map_singleton]
                  rw [List.map_congr_left hsame]; exact hpN
                rw [o_cl_loc hCN (hiN i hi) (by rw [hvi]; exact hG.ot_v i hiM) hsCL hpN0, hclN, hvi]
                simp only [List.map_append, List.map_singleton]
                rw [List.map_congr_left hsame, sumN_append_dec hsN hpN, sumN_singleton (hsN _ (by simp)),
                  spArg_app, hσcf, spArg_single]
              rw [hoT, hoN]
              apply psi_le_psi_arg
              have hσcot : isOT (psi sN yN z) = true := by rw [← hσcf]; exact hσc.1
              have hτcot : isOT (psi sT yT z) = true := by rw [← hτc]; exact hGT.ot_o c hcT
              by_cases hCv : ChgX M (r + L) false c
              · -- `v(c)` changes in `M.take x`: `o_T(c)` is a leaf
                have hTop := (chg_struct hx hR0 hZ2 hSD hZ1 hUAT hUAB hCv).1 rfl (show c < r + L by omega)
                have hleaf : τ.o c = psi (τ.v c) z z :=
                  o_of_no_counted hC1 hcT (hGT.ot_v c hcT) hTop.2.1
                rw [hτc] at hleaf
                simp only [psi.injEq] at hleaf
                rw [hleaf.2.1, step_leaf]
                have h1 : add B (psi sT z z) ≤ add B (psi sN yN z) := by
                  apply add_le_add_left
                  have := hIH
                  rw [hτc, hσcf, hleaf.2.1] at this
                  exact this
                exact le_trans h1 (add_le_step hσcot)
              · -- `v(c)` does not change: the same subscript
                have hvcT : τ.v c = ρ.v c := (hoff c (by omega)).2 hCv
                have hvcN : σ.v c = ρ.v c := (hoffD c hcr).2 (fun hd => hCv (depX_chgX hd))
                obtain ⟨y1, hy1⟩ := o_psi_sub hC1 hcT
                rw [sf_ot (hGT.ot_v c hcT), hvcT, hτc] at hy1
                obtain ⟨y2, hy2⟩ := o_psi_sub hCN hcN
                rw [sf_ot (by rw [hvcN]; exact hG.ot_v c hcM), hvcN, hσcf] at hy2
                simp only [psi.injEq] at hy1 hy2
                have hss : sN = sT := by rw [hy1.1, hy2.1]
                rw [hss] at hσcot ⊢
                have hyy : yT ≤ yN := by
                  have := hIH
                  rw [hτc, hσcf, hss] at this
                  rcases (le_iff _ _).mp this with h | h
                  · rcases psi_lt_psi_z_iff.mp h with h' | ⟨_, h'⟩
                    · exact absurd h' (lt_irrefl' _)
                    · exact le_of_lt h'
                  · simp only [psi.injEq] at h; rw [h.2.1]
                exact step_mono_child hτcot hσcot hyy
  intro b i hbK hi
  exact key _ hbK b i (le_refl _) hi

end

end Ytosk.AT0

#print axioms Ytosk.AT0.t0_mono_eng
