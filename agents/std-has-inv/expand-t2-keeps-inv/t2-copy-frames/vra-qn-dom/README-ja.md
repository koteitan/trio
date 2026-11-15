[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# vra-qn-dom

qn の場合: `r` の段での `s′ = v_N(q)` の成分（`T2VRAQNDom`）

状態: ⬜ 未証明

## 補題

qn の場合（`CL M r = Lc ++ [q]`、`q ≠ r`）。`V = v(r)`、`B = t2B V ρ Lc`、`s′ = qnS M ρ r L q` とする。`M` での `r` の段 `u`（`LevAt M ρ r u`）で `¬ V < u` となるものと、`s′` の段 `u` の成分 `g` について:

`g ≤ Ω_{s′}`、または `g ≤ B`、または `V` の段 `u` の成分 `d` で `g ≤ d`。

Lean: `T2VRAQNDom` (`V3T2VRASeed.lean`), `LevAt` (`V3T2VRA.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 86 集合で失敗 0 と測定されている。未証明。
- qn の種の枠のうち、`VSmallRAll` に要る部分である。`../../t2-seed-frames/qn-dom-f` と合わせると `T2SeedQNDom` が出る。
