[← Back](./) | [Chinese (Simplified)](README-zh-Hans.md) | [Chinese (Traditional)](README-zh-Hant.md) | [English](README.md) | [Japanese](README-ja.md) | [Korean](README-ko.md)

# A constructive proof of termination for the Trio Sequence System (incomplete)

## Goals and results

| Goal | Status |
|---|---|
| [Constructive proof of termination for the Trio Sequence System](#constructive-termination) | Incomplete |
| [Translation from extended Buchholz ψ to the Trio Sequence System](ebp2bms/README.md) | Formally proved |

The translation relates countable standard ψ-terms to standard trio sequences below SRO.
The [main theorems and proofs](ebp2bms/README.md#main-theorems) cover both directions and show that ranks agree.
Use the [Python implementation](ebp2bms/python/README.md) to compute examples.

<a id="constructive-termination"></a>

## Constructive proof of termination (incomplete)

[Lean code](lean/) · [Proof structure](lean/Final.lean) · [Research notes](STATUS.md)

Building on the [termination proof for pair sequences](https://github.com/koteitan/yet-another-pss-proof),
we aim to prove syntactically that expansion of three-row Bashicu matrices always terminates.
We first consider matrices in which entry $`z`$ in row $`3`$ satisfies $`z\lt 2`$.

The generator is the diagonal sequence with row $`3`$ capped at $`1`$. For $`v\geq 1`$ we have

```math
(0,0,0)(1,1,1)(2,2,2)[v]
=(0,0,0)(1,1,1)\cdots(v,v,1).
```

Here $`v`$ counts copies. This fragment includes the main branch of BM4-Analysis up to $`\psi(K)`$ (weakly compact).
We follow the BM4 section of Koteitan's [Mathematical definition of Bashicu matrices](https://googology.fandom.com/ja/wiki/ユーザーブログ:Koteitan/バシク行列の数式的定義), which also defines the ascending matrix $`A_{xy}`$.

- [lean/](lean/) contains the formalization of the constructive termination proof.
- [tools/](tools/) contains an executable BM4 model and verification tools.

## Resources

- [bms2dbms/tools/README-en.md](bms2dbms/tools/README-en.md) — the command-line tools `bms2dbms`, `dbms2yseq` and `bms2yseq`
  convert between two-row BMS normal forms, DBMS normal forms and Y sequences ([Japanese](bms2dbms/tools/README.md)).
  [algorithm-en.md](bms2dbms/tools/algorithm-en.md) describes the conversion algorithm and the results proved
  ([Japanese](bms2dbms/tools/algorithm.md)).
- [dom.md](dom.md) relates the `dom` function of the extended Buchholz OCF to the cases of BM4 expansion.
- `tools/normalize_sheet.py` normalizes the formatting of labels in the BM4-Analysis sheets and writes
  `tmp/fixed-sheet/` (ignored by version control) and `tools/omega_alpha_rows.tsv`.
- Extended Buchholz $`\psi`$ ↔ **three-row DBMS**
  — $`\alpha\lt \varepsilon_0`$ [Table 1](ebp2dbms/sheet/1/README-en.md) / $`\varepsilon_0\leq\alpha`$ [Table 2](ebp2dbms/sheet/2/README-en.md)
  ([Table 1 in Japanese](ebp2dbms/sheet/1/README.md)). The conversion uses
  [MrredsharkFan's `bmsToDbms`](https://github.com/MrredsharkFan/w-Y-global-lngi).
- Extended Buchholz $`\psi`$ ↔ trio sequences
  — correspondence tables
  $`M\leq\psi_0(\Omega_\omega)`$ [Table 0](ebp2bms/sheet/0/README-en.md) /
  $`\psi_0(\Omega_\omega)\leq M\lt \psi_0(\Omega_{\varepsilon_0})`$ [Table 1](ebp2bms/sheet/1/README-en.md) /
  $`\psi_0(\Omega_{\varepsilon_0})\leq M\leq\psi_0(\Omega_\Lambda)`$ [Table 2](ebp2bms/sheet/2/README-en.md) and algorithms
  $`\alpha\lt \varepsilon_0`$ [Algorithm 1](ebp2bms/algorithm/1/README-en.md) / $`\varepsilon_0\leq\alpha\lt \Lambda`$ [Algorithm 2](ebp2bms/algorithm/2/README-en.md)
  ([Table 0 in Japanese](ebp2bms/sheet/0/README.md)).
