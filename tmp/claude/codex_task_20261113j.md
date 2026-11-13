# codex 作業 19（2026-11-13、trio-claude から）

## 目的
残り `C2Kids5`（V3C2Shape2.lean の `T2C2Kids5`）の第 1 欄「c0 より前の兄弟 d で σ.o d = ρ.o d」を、
`upg M (c0 - 1) = some c0` の場合を除いて一般に証明し、残りを `T2C2Kids6` に狭めます。
- 実測（C2 の枠 2462 件）: 第 1 欄が効く（Lc0 ≠ []）のは 2 件、第 2 欄が効く（C2Len1 でなく CL M c0 ≠ []）のは 4 件。
- 方針: `C_dep_agree`（V3C2Shape2.lean:127）は形によらず「DepS M (SC2 M q r) に入らない呼び出しは値が一致」を返す。
  `depS_C2_inv`（同 :19）は C2Len1 の形で閉包を押さえている。これを形なしの押さえに替える。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3C2Kids6.lean
- import は `Ytosk.V3SibColLeaf`。namespace と open は同じです。
- lakefile.toml の roots の最後に "Ytosk.V3C2Kids6" を足してよいです。既存のファイルは変えないでください。

## 書いてほしいもの

1. 閉包の押さえ（形なし。仮定は必要に応じて増減してかまいません）:
```lean
theorem depS_C2_gen {M : Mat} {rk : Bool → Nat → Nat} (hR : Rk M rk) {q r c0 : Nat}
    (hpq : par M 0 q = some r) (hqb : col M q ≠ bump M r) (he2r : entry M 2 r = 0)
    (hpc0 : par M 0 c0 = some r) (hc0q : c0 < q)
    (hsub : ∀ i, r < i → i < M.length → Anc0 M r i)
    (hup : upg M (c0 - 1) ≠ some c0) :
    ∀ {b i}, DepS M (SC2 M q r) b i → i < M.length →
      Anc0 M q i ∨ rk true r ≤ rk b i ∨ c0 ≤ i := by
  sorry
```
   `hsub`（r より後ろの列はすべて r の子孫）は、x = r + L が最後の列で r の子孫であることから出ます（呼ぶ側で示してください）。
   帰納法は `depS_C2_inv` と同じ形です。各規則の見込み:
   - seed: 定義どおり。
   - ochild（o(i) が数える子 c の o を読む）: c ∈ q の部分木なら i は q の部分木か r（このとき rk true r ≤ rk true r）。
     c ≥ c0 なら、i ≥ c0 か、i < c0 < c で c0 は i の子孫なので i = r か r の祖先。r の祖先 i の子 c は r の部分木の外にあり、hsub に反する。
     順位の場合は `Rk` の ochild の不等式。
   - ov: 同じ番号で、rk false i < rk true i。
   - vpar（v(i) が v(P_1 i) を読む）: P_1 i は i の祖先なので、P_1 i が q の部分木なら i も、P_1 i ≥ c0 なら i > c0。
   - vupg（v(i) が v(upg i) を読む）: upg i = i + 1 か i の祖先。祖先なら vpar と同じ。i + 1 なら i + 1 ≥ c0 から i ≥ c0 か i = c0 − 1 で、後者は hup で除く。
     i + 1 = q なら i = q − 1 ≥ c0。
   - vbump（v(i) が bump の子 j の子 k の o を読む。e2 i ≠ 0）: j が k の親。j ≥ c0 なら i ≥ c0 か i = r（e2 r = 0 で除く）。
     j = r なら r は i の bump の子で e2 r = 1 となり he2r に反する。
   （DepS に他の規則があれば、同じ考え方で。閉じない規則があれば報告してください。）

2. 残りの定義:
```lean
def T2C2Kids6 (M : Mat) (ρ : Valn) (r L q : Nat) : Prop :=
  ∀ n, 2 ≤ n → ∀ σ, Cons (G2 M r L n) σ → Good3 (G2 M r L n) σ →
    ∀ Lc0 c0, CL M r = Lc0 ++ [c0] → ¬ C2Len1 M q c0 →
      (upg M (c0 - 1) = some c0 → ∀ d ∈ Lc0, σ.o d = ρ.o d) ∧
      (CL M c0 ≠ [] → ∀ s y, σ.o c0 = psi s y z → y ≠ z → ∃ yM, ρ.o c0 = psi s yM z ∧ y ≤ yM)

def C2Kids6 (M : Mat) (ρ : Valn) : Prop :=
  ∀ r L q k, r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
    (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2Kids6 M ρ r L q
```

3. 証明してほしい定理（前提は `c2Kids4_of5` と同じ）:
```lean
theorem c2Kids5_of6 {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    (h : C2Kids6 M ρ) : C2Kids5 M ρ := by
  sorry
```
   第 1 欄: upg M (c0 − 1) = some c0 なら h。そうでなければ `C_dep_agree` と手順 1 で、d ∈ Lc0 の o(d) は閉包に入らない
   （Anc0 q d は d < c0 < q で偽、rk true d < rk true r は d が r の数える子だから、c0 ≤ d は偽）。
   `C2_len1` の証明の 36〜42 行目あたり（第 1 欄の部分）が使い方の見本です。G2 と gexp の書き換えもそこを見てください。
   第 2 欄は h。

4. 最上位: res28（V3SibColLeaf.lean）の `hK5 : T2AtV3 (fun M ρ => C2Kids5 M ρ)` を `hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ)` に替えた
   `translation_order_res29`・`translation_surj_res29`。res28 に `(fun M ρ rk C hz h2 => c2Kids5_of6 C.std C.ne (coreW C.S C.I) hz h2 (hK6 M ρ rk C hz h2))`
   の形で渡す（T2AtV3 の引数の並びは res26 などの hVF の渡し方を見てください）。
   最後に `#print axioms` を depS_C2_gen、c2Kids5_of6、translation_order_res29、translation_surj_res29 について。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0 にしてください。sorry は残さないでください。
- 手順 1 で閉じない規則があれば、その規則と最後のゴールを報告してください（仮定を足して進めないでください）。
- 報告は chm でしてください。git は使わないでください。
