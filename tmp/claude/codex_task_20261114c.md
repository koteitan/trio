# codex 作業 24（2026-11-14、trio-claude から）

## 目的
残り `RPType`（V3RPType.lean）の証明の「値の側」を作る。値の右端の道（rpSucc がたどる道）が、次の「列の道」に一歩ずつ従うことを示す補題群。
（列の道が最後の列 x に届くことは、値を使わない構造の主張として後で扱う。設計は tmp/claude/handoff-20261113.md の「RPType」の節。）

列の道（tmp/claude/colwalk.py。o(Rt) から始めて、測った 11.5 万件すべてで x に届く）:
- o(i): 数える子があれば、最後の数える子 e の o(e) へ。なければ v(i) へ。
- v(i): e1 = 0 なら止まる。e2 = 0 で upg なしなら止まる（v = V + 1、後続）。upg k なら v(k) へ。
  e2 = 1 なら、bump の子がなければ止まる（ω(1)）。あれば最後の bump の子 j の最後の子 k の o(k) へ（j に子がなければ止まる）。

## ファイル
- 新規: /home/koteitan/proofs/trio/Ytosk/lean/Ytosk/V3RPStep.lean（import `Ytosk.V3RPType`、namespace 同じ）
- lakefile.toml の roots の最後に "Ytosk.V3RPStep" を足してよい。既存のファイルは変えない。

## 書いてほしいもの（文は目安。証明しやすい形に変えてよいが、変えた点は報告）
前提は共通して `Cons M ρ`・`Good3 M ρ`（必要なら `Rk M rk` と構造の不変条件 `sInv_std` など）、i < M.length。

1. o の一歩（数える子あり）:
   `CL M i = Lc ++ [e]` なら `rpSucc (ρ.o i) = (if ρ.o e = one then true else rpSucc (ρ.o e))`。
   - o(i) = ψ_{v(i)}(y)、y = spArg (ρ.v i) z (sumN ((CL M i).map ρ.o))（`o_cl_eq`）。y の最後の加数は、最後の一歩で引き金がなければ o(e)、
     引き金があれば H s y_e の最後の加数（低い部分があれば ψ_s(y_e)、なければ y_e の最後の加数で、y_e は Ω_{s+1} 以上の加数だけなので後続でない）。
   - 補助: 和の rpSucc は最後の加数の rpSucc（`rpSucc (app A B) = rpSucc B` の形、B ≠ z）。
2. o の一歩（数える子なし）: `CL M i = []` なら `rpSucc (ρ.o i) = (if ρ.v i ≠ z ∧ isSucc (ρ.v i) = false then rpSucc (ρ.v i) else false)`。
3. v の一歩（e1 ≠ 0、e2 = 0）:
   - upg なし: `isSucc (ρ.v i) = true`。
   - upg k: `rpSucc (ρ.v i) = rpSucc (ρ.v k)` かつ `isSucc (ρ.v i) = isSucc (ρ.v k)`（v(i) の最後の加数は last(v(k))）。
4. v の一歩（e1 ≠ 0、e2 ≠ 0）: bump の子がなければ `rpSucc (ρ.v i) = true`。最後の bump の子 j があり、j の子がなければ `rpSucc (ρ.v i) = true`。
   j の最後の子 k があれば `rpSucc (ρ.v i) = (if ρ.o k = one then true else rpSucc (ρ.o k))`。
   - `omega` の定義（Term.lean:61）は引数が大きいと別の形になる。その場合も rpSucc が保たれるかを確かめてください。保たれない形があれば報告。
5. 止まる所（t ごと）: 最後の列 x について、t = 1（e1 ≠ 0、e2 = 0）なら upg x = none で isSucc (ρ.v x) = true（rpSucc (ρ.o x) = false）、
   t = 2 なら bump の子がないので rpSucc (ρ.v x) = true、t = 0 なら ρ.o x = one。

## 確認
- 単体 check と全体ビルドを、どちらも exit 0。sorry なし。最後に #print axioms を各補題について。
- 偽になる文があれば、その項の形を報告してください（仮定を足して進めてよいが、足した仮定を報告）。
- 報告は chm で。git は使わない。
