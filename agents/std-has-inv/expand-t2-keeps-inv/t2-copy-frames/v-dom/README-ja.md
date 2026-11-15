[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# v-dom

写しの枠で `V′` の成分は押さえられる（`VDomU`）

状態: 🚨 未証明

## 補題

写しの枠 `(a, Lv)` と段 `u`（`T2VRAK` が与えるもの）で、`f = shf V V′` とする。`V′` の段 `u` の成分 `g` はすべて、

`g ≤ Ω_{f(a)}`、または `g ≤ sh V V′ (spArg(a, 0, ΣLv))`、または `f(a)` の段 `u` の成分 `d` で `g ≤ d`。

Lean: `VDomU` (`V3T2VRAK3.lean`), `vDomU_false` (`V3VDomUPrefix.lean`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 項だけの主張は偽である。「`V` は `V′` の加数の先頭部分」という前提をつけても偽（`vDomU_false`。項の大きさ 8〜9 で見つかった。`tmp/claude/vdomu_term.py`）。
- だから証明には、行列から来る `V = v_P(r)`・`V′ = v_N(r + L)`・`a = v_P(i)` の関係を使う必要がある。先頭部分の前提は、枠の 72〜74% で成り立つ。
- 86 集合で失敗 0 と測定されている。未証明。
