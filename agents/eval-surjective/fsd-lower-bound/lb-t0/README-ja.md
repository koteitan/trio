[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-t0

`t = 0` の下界（`HCntAtG0`・`HCntStep0`）

状態: 🟡 帰着済み（まだ未証明の補題から Lean で証明済み）

## 補題

`t = 0`、`n = k + 2`、`N = A[n] = A.take(r) ++ B^n` のとき、`r` の行 0 の祖先 `c < r` すべてで `fsD(o_A(c), k) ≤ o_N(c)`。

`HCntAtG0` は `c = g = P_0(r)` の場合。`HCntStep0` は同じ結論を使う。

Lean: `V3LBT0.lean` (`counted_root0`, `t0_y0_zero`, `t0_og_lb`), `V3LBT0Main.lean` (`t0_engine`, `t0_path`, `hCntAtG0_of`, `hCntStep0_of`, `translation_surj_res38`), `V3LBT0B.lean` (`t0_base_B`, `t0_base_P`, `hT0BaseB_of`, `hT0BaseP_of`, `translation_surj_res39`)

## ツリー

子はない。この補題は葉である。

依存（子ではない）: [std-has-inv](../../../std-has-inv/README-ja.md)

## ポイント

- このディレクトリに作業は残っていない。未証明の仮定は `std-has-inv` の葉である（`HDropV3`・`HFrameV3`・`T0SeedsN`・すべての標準形の `Inv3V3`）。
- 枠が変わるのは `g = P_0(r)` のまわりだけ。基の呼び出し: `r` が `g` の数える子なら `(o, g)`、`r` が `g` の bump の子なら `(v, g)`、`g` が `p = P_0(g)` の bump の子なら `(v, p)`。エンジンは `lb_engine_gen` を範囲 `X = r` で使う。
- 測定した基の類（`tmp/claude/t0base.py`。4 集合、各 6,000 行列まで、`n = 2, 3`）: A1（15,880）— 写しの根がすべて `g` の数える子。新しい引数は `omid` が `n − 1` 個と `o1`。A2（264）— 最初の写しの根が数えない子。写しは `n − 2` 個で、このとき `Y0 = 0`。B（3,726）— `r` が `g` の bump の子。P（854）— `g` が `p` の bump の子。
- 「どの写しの根が `g` の数える子か」の型は 2 つだけ: すべて、または最初以外すべて（`tmp/claude/t0base2.py`、`n = 2 … 4`）。
- 最後の写しの根の値 `o1` は、一般には `omid` と等しくない（A1 の 23%、B の 69% で違う）。`o1 ≤ omid` はいつも成り立つ。
- この設定では、つないだ付値はすべての列で `σ` と一致する。だからエンジンの仮定 `hEo`・`hEv` は「`N` での等式は `A` での等式」に帰着する。
- 基は狭義の下界を与える（`k = 0` に要る）。最後の写しが狭義の 1 歩を与える。
- 基での上界: `T0SeedsN` の S1・S2・S3。
