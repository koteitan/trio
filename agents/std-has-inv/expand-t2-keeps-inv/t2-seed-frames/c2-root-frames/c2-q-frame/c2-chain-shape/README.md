[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# c2-chain-shape

case C2: the row-0 path from `c₀` down to `q − 1` consists of counted links and bump links in `M` and in `M[n]` (`C2ChainShape`)

Status: 🚨 open

## Lemma

Case C2, `n ≥ 2`, `N = M[n]` (`G2 M r L n`), `CL_M(r) = pre ++ [c₀]`. Then `c₀ ≠ q − 1` and there is a chain from `c₀` down to `q − 1` (`ChainPath M N (q − 1) c₀`) whose links are
- counted links `a → b`: `b` is the last counted child of `a` in `M` and in `N` (`CountLink`), or
- bump links `a → c`: the last child `j` of `a` is its bump child in `M` and in `N`, and `c` is the last child of `j` in `M` and in `N` (`BumpLink`).

Lean: `C2ChainShape`, `ChainPath`, `CountLink`, `BumpLink` (`V3C2ChainAsm.lean`, namespace `Ytosk.AC2`); hypothesis `hC2Path` of the top theorems `translation_order_res48`, `translation_surj_res58`.

## Tree

No children. This lemma is a leaf.

## Points

- Measured (2026-11-20; `../probe_chainres.py`, `../probe_chainres_n3.log`; the 9 C2 sets at hand, 8,133 C2 matrices, `n = 2, 3`): every one of the 16,266 pairs has this shape; 12,322 counted links and 8,384 bump links. Earlier (`../probe_chaincut.py`): every changed column lies in the subtree of `c₀`.
- It is the C2 analogue of [c1-untop-path](../../../../t2-copy-frames/vra-seed-c/c1-last-dom/c1-lit-untop/c1-untop-path/README.md) (C1, untopped `c₀`), and it also asks the shape in `N`.
- No proof was attempted.
