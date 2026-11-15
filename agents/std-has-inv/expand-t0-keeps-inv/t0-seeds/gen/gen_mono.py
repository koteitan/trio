"""Generate Ytosk/lean/Ytosk/V3AT0SeedMono.lean (2026-11-15, agent T0): the bump term of the seed columns grows from
M.take x to M[n] (explicitly, no open lemma), so the absorption at the seed columns follows from the drop side.
The prefixes of the two structural proofs are copied from V3T0BadS2.t0_S2_of_sum and V3T0BadS3.t0_S3_of_sum.
usage: python3 gen_mono.py > ../seed-abs/draft_V3AT0SeedMono.lean"""
D = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
HERE = '/home/koteitan/proofs/trio/agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/'
def lines(f, a, b):
    L = open(D + f).read().split('\n')
    return '\n'.join(L[a - 1:b])
def rep(t, a, b, cnt=1):
    assert t.count(a) == cnt, (a, t.count(a))
    return t.replace(a, b)
pre = open(HERE + 'seed-abs/draft_pre.lean').read()
i0 = pre.index('/-- A sorted list splits at a bound. -/'); i1 = pre.index('end Ytosk.AT0')
general = pre[i0:i1]
out = []
out.append('''/-
**The bump term of the seed columns grows from `M.take x` to `M[n]`（2026-11-15、agents/…/t0-seeds/seed-abs）。**

`T = M.take x = N.take x`（`N = M[n]`）。種の列 `g`（S2: `r` が `g` の bump の子）・`p`（S3: `g` が `p` の bump の子）では、
bump の子の下の列の値が `T` から `N` で減らないことが具体的に分かる（依存する列を通らない）:
`W_T(g) ≤ W_N(g)`（`t0_mono_seedG`）、`W_T(p) ≤ W_N(p)`（`t0_mono_seedP`）。未証明の補題は使わない。

- `bumpW_prefix_le`（一般）: 接頭辞 `N.take k` から `N` へ、bump の子の下の値が減らなければ `bumpW` は減らない。
- `t0SeedAbsG_of_drop`・`t0SeedAbsP_of_drop`: 種の列での落とす側の吸収 `T0SeedAbsDropG`・`T0SeedAbsDropP`（V3AT0Abs）から
  `T0SeedAbsG`・`T0SeedAbsP`。`T0BumpMono` は要らない。
- `hSeeds_of_drop`: `HDropInputsV3` と 4 つの残り `T0S2SumW`・`T0SeedAbsDropG`・`T0S3Sum`・`T0SeedAbsDropP`（どれも `M` と
  `M.take x` だけの主張）から `hSeeds`。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen/gen_mono.py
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
head = '''/-- **`W_T(g) ≤ W_N(g)` at the seed column of S2** (`r` the bump child of `g`). -/
theorem t0_mono_seedG {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → col M r = bump M g → entry M 1 g ≠ 0 → entry M 2 g ≠ 0 →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) g ≤ bumpW (TRIO.gexp M r L 0 0 n) σ g := by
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
    rw [← htake]
    apply bumpW_prefix_le (show g < j' + L by omega)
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
'''
out.append(head + t + '\n' + tail)
# S3
t = lines('V3T0BadS3.lean', 209, 240)
t = rep(t, 't0NCtx_of I D', 't0NCtx2 I D')
head = '''/-- **`W_T(pp) ≤ W_N(pp)` at the seed column of S3** (`g` the bump child of `pp`). -/
theorem t0_mono_seedP {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} {r L : Nat}
    (I : Inv3C M ρ rk) (D : T0DropF2 M ρ rk) (hlen : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (he1 : entry M 1 (r + L) = 0)
    {n : Nat} (hn2 : 2 ≤ n) {σ : Valn} (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → ∀ pp, par M 0 g = some pp → entry M 1 pp ≠ 0 → entry M 2 pp ≠ 0 →
      col M g = bump M pp →
      bumpW (M.take (r + L)) (drop1 M (r + L) rk) pp ≤ bumpW (TRIO.gexp M r L 0 0 n) σ pp := by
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
    rw [← htake]
    apply bumpW_prefix_le (show pp < r + L by omega)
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
'''
out.append(head + t + '\n' + tail)
out.append('''
/-! ## 種の列の吸収を落とす側から -/

section
variable {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
  (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
  (he1 : entry M 1 (r + L) = 0)
include C hlen hL hp he1

/-- **`T0SeedAbsG`** from the drop side at `g` (no monotonicity hypothesis). -/
theorem t0SeedAbsG_of_drop (hd : T0SeedAbsDropG M ρ r L) : T0SeedAbsG M ρ r L := by
  intro n hn σ hCN g hg hjb h1 h2
  have I1 := C.pre (r + L) (by omega) (by omega)
  exact absAt_of_drop_mono (hd _ I1.cons g hg hjb h1 h2)
    (t0_mono_seedG (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg hjb h1 h2)

/-- **`T0SeedAbsP`** from the drop side at `pp` (no monotonicity hypothesis). -/
theorem t0SeedAbsP_of_drop (hd : T0SeedAbsDropP M ρ r L) : T0SeedAbsP M ρ r L := by
  intro n hn σ hCN g hg pp hpg h1 h2 hjb
  have I1 := C.pre (r + L) (by omega) (by omega)
  exact absAt_of_drop_mono (hd _ I1.cons g hg pp hpg h1 h2 hjb)
    (t0_mono_seedP (coreC C.S C.I) (t0DropF2_step C hlen hL hp he1) hlen hL hp he1 hn hCN g hg pp hpg h1 h2
      hjb)

end

/-- **The hypothesis `hSeeds` of `translation_order_res30`** from the drop inputs and four residuals about `M` and
`M.take x` alone: the two sum-level facts in the weak cases and the drop-side absorption at the two seed columns. -/
theorem hSeeds_of_drop (hDI : HDropInputsV3)
    (h2w : T0AtV3 (fun M ρ r L => T0S2SumW M ρ r L)) (h2a : T0AtV3 (fun M ρ r L => T0SeedAbsDropG M ρ r L))
    (h3s : T0AtV3 (fun M ρ r L => T0S3Sum M ρ r L)) (h3a : T0AtV3 (fun M ρ r L => T0SeedAbsDropP M ρ r L)) :
    T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ) :=
  hSeeds_of_sumsW hDI h2w
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsG_of_drop C hlen hL hp he1 (h2a M ρ rk C r L hlen hL hp he1))
    h3s
    (fun M ρ rk C r L hlen hL hp he1 => t0SeedAbsP_of_drop C hlen hL hp he1 (h3a M ρ rk C r L hlen hL hp he1))

end Ytosk.AT0

#print axioms Ytosk.AT0.bumpW_prefix_le
#print axioms Ytosk.AT0.t0_mono_seedG
#print axioms Ytosk.AT0.t0_mono_seedP
#print axioms Ytosk.AT0.hSeeds_of_drop
''')
print('\n\n'.join(out))
