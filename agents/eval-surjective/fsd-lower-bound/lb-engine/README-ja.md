[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-engine

1 つの枠についての項の補題と、上下の組を鎖に沿って運ぶエンジン

状態: ✅ 証明済み

## 補題

項の補題（項はすべて標準形、`y` は後続でない）:

- `step_lb`: `η ≠ 0` で `fsD(ψ_s(y), η) ≤ ψ_{s′}(y′) ≤ ψ_s(y)` ならば、`fsD(step(v, pre, ψ_s(y)), η) ≤ step(v, pre, ψ_{s′}(y′))`
- `step_ub`: 同じ上下のもとで、`step(v, pre, ψ_{s′}(y′)) ≤ step(v, pre, ψ_s(y))`（`y = 0` のときは、新しい子で引き金が立たないこと）
- `omega_lb`: `fsD(ψ_s(y), η) ≤ R ≤ ψ_s(y)` ならば、`fsD(ω^(B + ψ_s(y)), η) ≤ ω^(B + R)`
- `step_lb_strict`・`omega_lb_strict`: 下界が狭義のときの同じ主張。すべての `η` で成り立つ
- `step_lb_succ`: `fsD(step(v, pre, ψ_s(Y + 1)), k) ≤ spArg(v, pre, ψ_s(Y)·(k + 1))`。`step_lb_succ0`: `Y = 0` なら写し `k` 個で足りる
- `omega_lb_succ`: `fsD(ω^(B + ψ_s(Y + 1)), k) ≤ ω^(B + ψ_s(Y)·(k + 1))`

関係: 単項の `RO η a a′`（`a = ψ_s(y)`、`a′ = ψ_{s′}(y′)`、`a ≠ 1`、`fsD(a, η) ≤ a′ ≤ a`、かつ `η ≠ 0` または下界が狭義）。和の `RS η v v′`（`v = B + W`、`v′ = B + Q + W′`、`Q` の加数はすべて `[W′, W)` にあり、`RO η W W′`）。

エンジン: `lb_engine`（基は葉 `x`）と `lb_engine_gen`（範囲 `X ≤ x` と、基の呼び出しの集合 `Bo`・`Bv`）。基の呼び出しで関係が成り立ち、依存の集合のほかの呼び出しは等式が変わらず、集合のどの呼び出しも集合の中の依存がちょうど 1 つならば、集合のすべての呼び出しで関係が成り立つ。

Lean: `V3LBTerm.lean` (`step_lb`, `step_ub`, `omega_lb`, `step_lb_strict`, `omega_lb_strict`), `V3LBSucc.lean` (`step_lb_succ`, `step_lb_succ0`, `omega_lb_succ`), `V3LBEngine.lean` (`RO`, `RS`, `lb_engine`), `V3LBEngineG.lean` (`lb_engine_gen`)

## ツリー

子はない。この補題は葉である。

## ポイント

- 仮定なしで証明済み。`lb-t1` と `lb-t0` が使う。
- どちらのエンジンも、依存の集合 `DepX M x b i`（`o(x)` に届く呼び出し）と、つないだ付値 `glueQ` で述べてある。`t = 2` にはこれでは狭い。`../lb-t2/engine-on-call-set` を見る。
- `lb_engine_gen` の仮定: `hBo`・`hBv`（基での関係）、`hEo`・`hEv`（基でない呼び出しの等式が変わらない）、`hOS`・`hVS`（形: 集合の中の依存がちょうど 1 つ）、`hSo`・`hSv`、`hScO`（数える子だけ）、`hScU`、`hScB`、`hLeaf`（葉の親の枠についての 3 つの選択肢）。
- 総当たりの試験: `tmp/claude/lb/terms.py`（標準形・`fsD`・生成）、`test_L1.py`、`test_L1m.py`、`test_L1n.py`（上界なし: 偽）、`test_L1z.py`、`test_L2.py`、`test_L2z.py`、`test_succ.py`。`test_succ.py` は大きさ (4, 3, 4) で通った。(5, 4, 5) は制限時間内に終わらなかった。
- Python の模型では、`count` は Lean と同じく加数の個数でなければならない。末尾の 1 の個数を数える版で、試験の結果を 1 度誤った。
- `step_lb_succ` には写しが `k + 1` 個要る。引き金が立ち、`Y` に低い部分がないとき、最初の 1 個が吸収される。
