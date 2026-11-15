"""Generate Ytosk/lean/Ytosk/V3AT0SeedMono.lean (2026-11-15, agent T0): the bump term of the seed columns grows from
M.take x to M[n] (explicitly, no open lemma), so the absorption at the seed columns follows from the drop side.
The prefixes of the two structural proofs are copied from V3T0BadS2.t0_S2_of_sum and V3T0BadS3.t0_S3_of_sum.
usage: python3 gen_mono.py > draft_V3AT0SeedMono.lean"""
D = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
HERE = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/'
def lines(f, a, b):
    L = open(D + f).read().split('\n')
    return '\n'.join(L[a - 1:b])
def rep(t, a, b, cnt=1):
    assert t.count(a) == cnt, (a, t.count(a))
    return t.replace(a, b)
pre = open(HERE + 'draft_pre.lean').read()
i0 = pre.index('/-- A sorted list splits at a bound. -/'); i1 = pre.index('end Ytosk.AT0')
general = pre[i0:i1]
out = []
out.append('''/-
**The bump term of the seed columns grows from `M.take x` to `M[n]`（2026-11-15、agents/…/t0-seeds）。**

`T = M.take x = N.take x`（`N = M[n]`）。種の列 `g`（S2: `r` が `g` の bump の子）・`p`（S3: `g` が `p` の bump の子）では、
bump の子の下の列の値が `T` から `N` で減らないことが具体的に分かる（依存する列を通らない）:
`W_T(g) ≤ W_N(g)`（`t0_mono_seedG`）、`W_T(p) ≤ W_N(p)`（`t0_mono_seedP`）。未証明の補題は使わない。
`v` も同じ: `v_T(g) ≤ v_N(g)`、`v_T(p) ≤ v_N(p)`（`t0_mono_seedG_full`・`t0_mono_seedP_full`）。

- `bumpW_prefix_le`（一般）: 接頭辞 `N.take k` から `N` へ、bump の子の下の値が減らなければ `bumpW` は減らない。
- 落とす側の吸収 `AbsDropAt`（V3AT0Abs）が種の列で成り立てば `AbsAt M N` が出る（`absAt_of_drop_mono`）。落とす側の吸収は
  S3 の種の列で偽になりうる（38 列の標準形、agents/…/t0-seeds/README.md）ので、仮定にはしない。
- 残り（例外の場合だけ）:
  - `T0SeedS2R`: S2 で、`r` の子が弱く変わるか、`g` で落とす側の吸収が破れるとき。
  - `T0SeedS3R`: S3 で、`r` での落としが弱いか、`p` で落とす側の吸収が破れるとき。
  - 細かい道の残り `T0SeedAbsGW`・`T0SeedAbsPW`: 落とす側の吸収が破れる種の列での `AbsAt M N`。
- `hSeeds_of_R`: `HDropInputsV3` と `T0SeedS2R`・`T0SeedS3R` から `hSeeds`。
- `hSeeds_of_weak`: `HDropInputsV3` と `T0S2SumW`・`T0SeedAbsGW`・`T0S3Sum`・`T0SeedAbsPW` から `hSeeds`。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen_mono.py
-/
import Ytosk.V3AT0Abs
import Ytosk.V3AT0S2W

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.WfAbsW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
''')
out.append(general)
# S2
t = lines('V3T0BadS2.lean', 293, 336)
t = rep(t, 't0NCtx_of I D', 't0NCtx2 I D')
t = rep(t, "PV M ρ ρ' k", "PV2 M ρ ρ' k")
head = '''/-- **`W_T(g) ≤ W_N(g)` and `v_T(g) ≤ v_N(g)` at the seed column of S2** (`r` the bump child of `g`). -/
theorem t0_mono_seedG_full {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) g ≤ bumpW (TRIO.gexp M r L 0 0 n) σ g ∧
        (drop1 M (r + L) rk).v g ≤ σ.v g := by
'''
tail = '''    have hOTc : ∀ i, j' ≤ i → i < N.length → isOT (σ.o i) = true := by
      intro i hri hiN'
      have hph : phi0 j' L i < j' + L := by
        unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - j') hL; omega
      rw [(K.σB i hri hiN').1]
      unfold tauN
      simp only [if_neg (show ¬ i < j' by omega)]
      split_ifs
      · exact isOT_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN
      · exact I.good.ot_o _ (by omega)
      · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
    have hchNg : children N g = children M g ++ (List.range (n - 1)).map (fun k => j' + (k + 1) * L) :=
      children_g0 hlen hL hp hn hg
    have hcopyge : ∀ j ∈ (List.range (n - 1)).map (fun k => j' + (k + 1) * L), j' + L ≤ j := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    have hpreF : ∀ j ∈ children M g, j < j' → ∀ e ∈ children N j, e < j' ∧ σ.o e = ρ.o e := by
      intro j hj hjr e he
      have hjL : j ∈ Lb := by
        rw [hch] at hj
        rcases List.mem_append.mp hj with h | h
        · exact h
        · simp at h; omega
      have hdg : par M 0 j' ≠ some j := by
        intro h'; rw [hg] at h'; cases h'; have := (mem_children hj).1; omega
      have he' : e ∈ children M j := by
        have h := children_pre0 hlen hL hp hn hjr hdg
        rw [← h]; exact he
      have her := children_lt_r hlen hL hp hjr hdg he'
      exact ⟨her, (K.offD e her).1 (hLnd j hjL e he').2⟩
    have htake : N.take (j' + L) = M.take (j' + L) := gexp_take_x hlen (by omega)
    have hmono : bumpW (N.take (j' + L)) ρ' g ≤ bumpW N σ g ∧
        isOT (bumpW (N.take (j' + L)) ρ' g) = true ∧ isOT (bumpW N σ g) = true := by
      apply bumpW_prefix_le_full (show g < j' + L by omega)
      · intro j hj hjx hb e he hex
        rw [hchNg] at hj
        rcases List.mem_append.mp hj with hjM | hjc
        · by_cases hjr : j < j'
          · obtain ⟨her, heq⟩ := hpreF j hjM hjr e he
            rw [heq]; exact (hdrop e (by omega)).1.le
          · have hjeq : j = j' := by have := children_g_le hlen hL hp hg hjM; omega
            rw [hjeq] at he
            have hch0 : children N j' =
                ((children M j').filter (fun c => decide (c < j' + L))).map (shk j' 0) := by
              have h := children_copy0 hlen hL hp hn (k := 0) (q := 0) (by omega) hL
              simpa only [Nat.zero_mul, Nat.add_zero] using h
            rw [hch0] at he
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
            rw [List.mem_filter] at hc
            have hcgt := (mem_children hc.1).1
            have hcx : c < j' + L := by simpa using hc.2
            obtain ⟨q', rfl⟩ : ∃ q', c = j' + q' := ⟨c - j', by omega⟩
            have hsh : shk j' 0 (j' + q') = j' + (0 * L + q') := by
              unfold shk; rw [if_pos (by omega)]; omega
            rw [hsh, (K.σB _ (by omega) (by rw [hlN]; omega)).1, tau_o_mid (by omega) (by omega) (by omega)]
            have e0 : j' + (0 * L + q') = j' + q' := by omega
            rw [e0]
            exact (hdrop (j' + q') (by omega)).1.le
        · have := hcopyge j hjc; omega
      · intro j hj hjx hb e he hex
        exact K.GT.ot_o e (by rw [List.length_take]; omega)
      · intro j hj hb e he
        rw [hchNg] at hj
        have heN := (mem_children he).2
        have hje := (mem_children he).1
        by_cases hjr : j < j'
        · have hjM : j ∈ children M g := by
            rcases List.mem_append.mp hj with h | h
            · exact h
            · have := hcopyge j h; omega
          obtain ⟨her, heq⟩ := hpreF j hjM hjr e he
          rw [heq]; exact I.good.ot_o e (by omega)
        · exact hOTc e (by omega) heN
    rw [htake] at hmono
    refine ⟨hmono.1, ?_⟩
    -- the forms of `v(g)` in `M.take x` and in `N`
    have hgx : g < j' + L := by omega
    have hgT : g < (M.take (j' + L)).length := by rw [List.length_take]; omega
    have hgN : g < N.length := by rw [hlN]; omega
    have hRk1 : Rk (M.take (j' + L)) rk :=
      rk_take (by omega) I.rank (hcnt_t1 hlen I.r0p I.z2 I.sd I.z1 I.uat)
    have hVot : isOT (vOpt ρ (par M 1 g)) = true := by
      cases hpp : par M 1 g with
      | none => rfl
      | some m => exact I.good.ot_v m (by have := par_lt M 1 g m hpp; omega)
    have hVT : vOpt ρ' (par (M.take (j' + L)) 1 g) = vOpt ρ (par M 1 g) :=
      vOpt_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good K.C1 hRk1 hgx
    have hVN : vOpt σ (par N 1 g) = vOpt ρ (par M 1 g) := by
      rw [par1_pre0 hlen hL hp hn hgr]
      cases hpp : par M 1 g with
      | none => rfl
      | some m =>
        have := par_lt M 1 g m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)
    have evT : ρ'.v g = add (vOpt ρ (par M 1 g)) (bumpW (M.take (j' + L)) ρ' g) := by
      have h := (K.C1 g hgT).2
      unfold vRhs at h
      rw [entry_take M 1 hgx, entry_take M 2 hgx, if_neg h1, if_neg h2, hVT] at h
      change ρ'.v g = sf (add (vOpt ρ (par M 1 g)) (bumpW (M.take (j' + L)) ρ' g)) at h
      rw [sf_ot (isOT_add hVot hmono.2.1)] at h
      exact h
    have evN : σ.v g = add (vOpt ρ (par M 1 g)) (bumpW N σ g) := by
      have h := (hCN g hgN).2
      unfold vRhs at h
      rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2, hVN] at h
      change σ.v g = sf (add (vOpt ρ (par M 1 g)) (bumpW N σ g)) at h
      rw [sf_ot (isOT_add hVot hmono.2.2)] at h
      exact h
    rw [evT, evN]
    exact add_le_add_left _ hmono.1
'''
out.append(head + t + '\n' + tail)
# S3
t = lines('V3T0BadS3.lean', 209, 240)
t = rep(t, 't0NCtx_of I D', 't0NCtx2 I D')
head = '''/-- **`W_T(pp) ≤ W_N(pp)` and `v_T(pp) ≤ v_N(pp)` at the seed column of S3** (`g` the bump child of `pp`). -/
theorem t0_mono_seedP_full {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp ≤ bumpW (TRIO.gexp M r L 0 0 n) σ pp ∧
        (drop1 M (r + L) rk).v pp ≤ σ.v pp := by
'''
tail = '''    have hlN := lenN0 hlen hn (M := M) (L := L)
    have hnL : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    have hdrop : ∀ k, k < r + L → PO ρ (drop1 M (r + L) rk) k ∧ PV2 M ρ (drop1 M (r + L) rk) k := by
      have h := D.po
      rwa [show M.length - 1 = r + L by omega] at h
    have hOTc : ∀ i, r ≤ i → i < (TRIO.gexp M r L 0 0 n).length → isOT (σ.o i) = true := by
      intro i hri hiN'
      have hph : phi0 r L i < r + L := by
        unfold phi0; rw [if_neg (by omega)]; have := Nat.mod_lt (i - r) hL; omega
      rw [(K.σB i hri hiN').1]
      unfold tauN
      simp only [if_neg (show ¬ i < r by omega)]
      split_ifs
      · exact isOT_omid hlen hL hp hn I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN
      · exact I.good.ot_o _ (by omega)
      · exact K.GT.ot_o _ (by rw [List.length_take]; omega)
    have hrp : par M 0 r ≠ some pp := by rw [hg]; intro h; cases h; omega
    have hchNp : children (TRIO.gexp M r L 0 0 n) pp = children M pp :=
      children_pre0 hlen hL hp hn (by omega) hrp
    have hchNg : children (TRIO.gexp M r L 0 0 n) j' =
        children M j' ++ (List.range (n - 1)).map (fun k => r + (k + 1) * L) :=
      children_g0 hlen hL hp hn hg
    have hcopyge : ∀ j ∈ (List.range (n - 1)).map (fun k => r + (k + 1) * L), r + L ≤ j := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      have : L ≤ (k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
      omega
    have hpreL : ∀ d ∈ Lb, ∀ e ∈ children (TRIO.gexp M r L 0 0 n) d, e < r ∧ σ.o e = ρ.o e := by
      intro d hd e he
      have hdj := hLj d hd
      have hdg : par M 0 r ≠ some d := fun h =>
        (hLnd d hd r (mem_children_iff.mpr ⟨by omega, h⟩)).2 hDr
      have he' : e ∈ children M d := by
        have h := children_pre0 hlen hL hp hn (show d < r by omega) hdg
        rw [← h]; exact he
      have her := children_lt_r hlen hL hp (show d < r by omega) hdg he'
      exact ⟨her, (K.offD e her).1 (hLnd d hd e he').2⟩
    have hpreK : ∀ e ∈ children M j', e < r → σ.o e = ρ.o e := by
      intro e he her
      have heK : e ∈ Kb := by
        rw [hchj] at he
        rcases List.mem_append.mp he with h | h
        · exact h
        · simp at h; omega
      exact (K.offD e her).1 (hKnd e heK)
    have htake : (TRIO.gexp M r L 0 0 n).take (r + L) = M.take (r + L) := gexp_take_x hlen (by omega)
    have hmono : bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) (drop1 M (r + L) rk) pp ≤
          bumpW (TRIO.gexp M r L 0 0 n) σ pp ∧
        isOT (bumpW ((TRIO.gexp M r L 0 0 n).take (r + L)) (drop1 M (r + L) rk) pp) = true ∧
        isOT (bumpW (TRIO.gexp M r L 0 0 n) σ pp) = true := by
      apply bumpW_prefix_le_full (show pp < r + L by omega)
      · intro j hj hjx hb e he hex
        rw [hchNp, hch] at hj
        rcases List.mem_append.mp hj with hjL | hjg
        · obtain ⟨her, heq⟩ := hpreL j hjL e he
          rw [heq]; exact (hdrop e (by omega)).1.le
        · simp only [List.mem_singleton] at hjg
          rw [hjg, hchNg] at he
          rcases List.mem_append.mp he with heM | hec
          · by_cases her : e < r
            · rw [hpreK e heM her]; exact (hdrop e (by omega)).1.le
            · have heq : e = r := by have := children_g_le hlen hL hp hg heM; omega
              rw [heq]
              have h0 := K.σmid 0 (by omega)
              simp only [Nat.zero_mul, Nat.add_zero] at h0
              rw [h0]; exact K.le
          · have := hcopyge e hec; omega
      · intro j hj hjx hb e he hex
        exact K.GT.ot_o e (by rw [List.length_take]; omega)
      · intro j hj hb e he
        have heN := (mem_children he).2
        rw [hchNp, hch] at hj
        rcases List.mem_append.mp hj with hjL | hjg
        · obtain ⟨her, heq⟩ := hpreL j hjL e he
          rw [heq]; exact I.good.ot_o e (by omega)
        · simp only [List.mem_singleton] at hjg
          by_cases her : e < r
          · have heM : e ∈ children M j' := by
              rw [hjg, hchNg] at he
              rcases List.mem_append.mp he with h | h
              · exact h
              · have := hcopyge e h; omega
            rw [hpreK e heM her]; exact I.good.ot_o e (by omega)
          · exact hOTc e (by omega) heN
    rw [htake] at hmono
    refine ⟨hmono.1, ?_⟩
    -- the forms of `v(pp)` in `M.take x` and in `N`
    have hpx : pp < r + L := by omega
    have hpT : pp < (M.take (r + L)).length := by rw [List.length_take]; omega
    have hpN : pp < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
    have hRk1 : Rk (M.take (r + L)) rk :=
      rk_take (by omega) I.rank (hcnt_t1 hlen I.r0p I.z2 I.sd I.z1 I.uat)
    have hVot : isOT (vOpt ρ (par M 1 pp)) = true := by
      cases hpp : par M 1 pp with
      | none => rfl
      | some m => exact I.good.ot_v m (by have := par_lt M 1 pp m hpp; omega)
    have hVT : vOpt (drop1 M (r + L) rk) (par (M.take (r + L)) 1 pp) = vOpt ρ (par M 1 pp) :=
      vOpt_take hx I.r0p I.z2 I.sd I.z1 I.uat I.uab I.cons I.good K.C1 hRk1 hpx
    have hVN : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 pp) = vOpt ρ (par M 1 pp) := by
      rw [par1_pre0 hlen hL hp hn (by omega)]
      cases hpp : par M 1 pp with
      | none => rfl
      | some m =>
        have := par_lt M 1 pp m hpp
        exact (K.offD m (by omega)).2 (hpnd m hpp)
    have evT : (drop1 M (r + L) rk).v pp =
        add (vOpt ρ (par M 1 pp)) (bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp) := by
      have h := (K.C1 pp hpT).2
      unfold vRhs at h
      rw [entry_take M 1 hpx, entry_take M 2 hpx, if_neg h1, if_neg h2, hVT] at h
      change (drop1 M (r + L) rk).v pp =
        sf (add (vOpt ρ (par M 1 pp)) (bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp)) at h
      rw [sf_ot (isOT_add hVot hmono.2.1)] at h
      exact h
    have evN : σ.v pp = add (vOpt ρ (par M 1 pp)) (bumpW (TRIO.gexp M r L 0 0 n) σ pp) := by
      have h := (hCN pp hpN).2
      unfold vRhs at h
      rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg h2, hVN] at h
      change σ.v pp = sf (add (vOpt ρ (par M 1 pp)) (bumpW (TRIO.gexp M r L 0 0 n) σ pp)) at h
      rw [sf_ot (isOT_add hVot hmono.2.2)] at h
      exact h
    rw [evT, evN]
    exact add_le_add_left _ hmono.1
'''
out.append(head + t + '\n' + tail)
out.append('''
/-- **`W_T(g) ≤ W_N(g)` at the seed column of S2.** -/
theorem t0_mono_seedG {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) g ≤ bumpW (TRIO.gexp M r L 0 0 n) σ g :=
  fun g hg hjb h1 h2 => (t0_mono_seedG_full I D hlen hL hp he1 hn2 hCN g hg hjb h1 h2).1

/-- **`W_T(pp) ≤ W_N(pp)` at the seed column of S3.** -/
theorem t0_mono_seedP {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp ≤ bumpW (TRIO.gexp M r L 0 0 n) σ pp :=
  fun g hg pp hpg h1 h2 hjb => (t0_mono_seedP_full I D hlen hL hp he1 hn2 hCN g hg pp hpg h1 h2 hjb).1
''')
out.append('''
/-! ## 種の列の吸収 -/

/-- **Residual: the absorption at the seed column of S2 where the drop side fails** (`r` the bump child of `g`):
if the drop-side absorption at `g` fails, still `AbsAt M M[n] g`. -/
def T0SeedAbsGW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      ¬ AbsDropAt M (r + L) ρ τ g → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ g

/-- **Residual: the absorption at the seed column of S3 where the drop side fails** (`g` the bump child of `pp`). -/
def T0SeedAbsPW (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp → ¬ AbsDropAt M (r + L) ρ τ pp → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ pp

/-- **Residual: S2 in the exceptional cases**: a child `k < x` of `r` changes weakly in `M.take x`
(`o_τ(k) ≠ o_ρ(k)` and not `v_τ(k) ⊴ v_ρ(k)`), or the drop-side absorption at `g` fails. -/
def T0SeedS2R (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      ((∃ k ∈ children M r, k < r + L ∧ τ.o k ≠ ρ.o k ∧ ¬ LhdE (τ.v k) (ρ.v k)) ∨
        ¬ AbsDropAt M (r + L) ρ τ g) → Lhd z (σ.v g) (ρ.v g)

/-- **Residual: S3 in the exceptional cases**: the drop at `r` is weak (not `o_τ(r) ◁ o_ρ(r)`), or the drop-side
absorption at `pp` fails. -/
def T0SeedS3R (M : Mat) (ρ : Valn) (r L : Nat) : Prop :=
  ∀ τ, Cons (M.take (r + L)) τ → ∀ n, 2 ≤ n → ∀ σ, Cons (TRIO.gexp M r L 0 0 n) σ →
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      (¬ Lhd z (τ.o r) (ρ.o r) ∨ ¬ AbsDropAt M (r + L) ρ τ pp) → Lhd z (σ.v pp) (ρ.v pp)

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0)
include C hlen hL hp he1

/-- **`T0SeedAbsG`** from the residual where the drop side fails (the rest by the monotonicity at `g`). -/
theorem t0SeedAbsG_of_W (hd : T0SeedAbsGW M ρ r L) : T0SeedAbsG M ρ r L := by
  intro n hn σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g
  · exact absAt_of_drop_mono hA
      (t0_mono_seedG (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg hjb h1 h2)
  · exact hd _ I1.cons n hn σ hCN g hg hjb h1 h2 hA

/-- **`T0SeedAbsP`** from the residual where the drop side fails (the rest by the monotonicity at `pp`). -/
theorem t0SeedAbsP_of_W (hd : T0SeedAbsPW M ρ r L) : T0SeedAbsP M ρ r L := by
  intro n hn σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp
  · exact absAt_of_drop_mono hA
      (t0_mono_seedP (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg pp hpg h1 h2
        hjb)
  · exact hd _ I1.cons n hn σ hCN g hg pp hpg h1 h2 hjb hA

/-- **S2 at a step** from the drop inputs and S2 in the exceptional cases. -/
theorem t0SeedS2_of_R (R : DropInputsV3 M ρ rk) (h : T0SeedS2R M ρ r L) : T0SeedS2 M ρ r L := by
  intro n hn2 σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hw : (∃ k ∈ children M r, k < r + L ∧ (drop1 M (r + L) rk).o k ≠ ρ.o k ∧
      ¬ LhdE ((drop1 M (r + L) rk).v k) (ρ.v k)) ∨ ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g
  · exact h _ I1.cons n hn2 σ hCN g hg hjb h1 h2 hw
  · have hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) g := by
      by_contra h'; exact hw (Or.inr h')
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have hlT : (M.take (r + L)).length = r + L := by rw [List.length_take]; omega
    have hsum : T0S2Sum M ρ r L := t0S2Sum_of_W C hlen hL hp he1 R (fun τ hτ g' hg' hjb' h1' h2' hex => by
      exfalso
      obtain ⟨k, hk, hkx, hne, hnl⟩ := hex
      have hag := agree_of_cons I1.cons hτ I1.rank
      have hko := (hag k (by rw [hlT]; exact hkx)).1
      have hkv := (hag k (by rw [hlT]; exact hkx)).2
      exact hw (Or.inl ⟨k, hk, hkx, by rw [hko]; exact hne, by rw [hkv]; exact hnl⟩))
    exact t0_S2_sum2 IC hDC hlen hL hp he1 (hsum _ I1.cons g hg hjb h1 h2) hn2 hCN
      (fun g' hg' hjb' h1' h2' => by
        have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
        rw [hgg]
        exact absAt_of_drop_mono hA (t0_mono_seedG IC hDC hlen hL hp he1 hn2 hCN g hg hjb h1 h2))
      g hg hjb h1 h2

/-- **S3 at a step** from S3 in the exceptional cases. -/
theorem t0SeedS3_of_R (h : T0SeedS3R M ρ r L) : T0SeedS3 M ρ r L := by
  intro n hn2 σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  by_cases hw : ¬ Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r) ∨
      ¬ AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp
  · exact h _ I1.cons n hn2 σ hCN g hg pp hpg h1 h2 hjb hw
  · have hl : Lhd z ((drop1 M (r + L) rk).o r) (ρ.o r) := by
      by_contra h'; exact hw (Or.inl h')
    have hA : AbsDropAt M (r + L) ρ (drop1 M (r + L) rk) pp := by
      by_contra h'; exact hw (Or.inr h')
    have IC := coreC C.S C.I
    have hDC := t0DropF2_step C hlen hL hp he1
    have K := t0NCtx2 IC hDC hlen hL hp he1 hn2 hCN
    obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp (by omega) C.S.r0p C.S.z2 C.S.sibDec C.S.z1c C.S.uat C.S.uab he1
      (C.S.r12 _ he1) hn2 C.I.cons C.I.good
    have hsum : Lhd z (app (omid M r L ρ) ((drop1 M (r + L) rk).o r)) (ρ.o r) := by
      rw [hom, hor]; rw [hor] at hl
      exact lhd_sum_of_lhd hl (by rw [← hom]; exact K.le)
    exact t0_S3_sum2 IC hDC hlen hL hp he1 hsum hn2 hCN
      (fun g' hg' pp' hpg' h1' h2' hjb' => by
        have hgg : g' = g := Option.some.inj (hg'.symm.trans hg)
        rw [hgg] at hpg'
        have hpp : pp' = pp := Option.some.inj (hpg'.symm.trans hpg)
        rw [hpp]
        exact absAt_of_drop_mono hA (t0_mono_seedP IC hDC hlen hL hp he1 hn2 hCN g hg pp hpg h1 h2 hjb))
      g hg pp hpg h1 h2 hjb

end

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the drop inputs and S2, S3 in their exceptional
cases only. -/
theorem hSeeds_of_R (hDI : HDropInputsV3)
    (h2 : T0AtV3 (fun M ρ r L => T0SeedS2R M ρ r L)) (h3 : T0AtV3 (fun M ρ r L => T0SeedS3R M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_S2_S3
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS2_of_R C hlen hL hp he1
      (hDI M ρ rk C.std C.ne (by omega) C.I) (h2 M ρ rk C r L hlen hL hp he1))
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedS3_of_R C hlen hL hp he1 (h3 M ρ rk C r L hlen hL hp he1))

/-- **`hSeeds` by the finer route**: the sum-level facts in the weak cases and the absorption at the seed columns
where the drop side fails. -/
theorem hSeeds_of_weak (hDI : HDropInputsV3)
    (h2w : T0AtV3 (fun M ρ r L => T0S2SumW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsGW M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsPW M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_sumsW hDI h2w
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsG_of_W C hlen hL hp he1 (h2a M ρ rk C r L hlen hL hp he1))
    h3s
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsP_of_W C hlen hL hp he1 (h3a M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.bumpW_prefix_le
#print axioms Ytosk.AT0.t0_mono_seedG_full
#print axioms Ytosk.AT0.t0_mono_seedP_full
#print axioms Ytosk.AT0.hSeeds_of_R
#print axioms Ytosk.AT0.hSeeds_of_weak
''')
print('\n\n'.join(out))
