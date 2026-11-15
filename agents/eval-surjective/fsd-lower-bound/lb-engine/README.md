[← Back](../README.md) | [English](README.md) | [Japanese](README-ja.md)

# lb-engine

the term lemmas for one frame, and the engine that carries the bounds along the chain

Status: ✅ proved

## Lemma

Term lemmas (all terms in standard form, `y` not a successor):

- `step_lb`: if `η ≠ 0` and `fsD(ψ_s(y), η) ≤ ψ_{s′}(y′) ≤ ψ_s(y)`, then `fsD(step(v, pre, ψ_s(y)), η) ≤ step(v, pre, ψ_{s′}(y′))`,
- `step_ub`: under the same bounds, `step(v, pre, ψ_{s′}(y′)) ≤ step(v, pre, ψ_s(y))` (if `y = 0`, the new child must not trigger),
- `omega_lb`: if `fsD(ψ_s(y), η) ≤ R ≤ ψ_s(y)`, then `fsD(ω^(B + ψ_s(y)), η) ≤ ω^(B + R)`,
- `step_lb_strict`, `omega_lb_strict`: the same with a strict lower bound, for every `η`,
- `step_lb_succ`: `fsD(step(v, pre, ψ_s(Y + 1)), k) ≤ spArg(v, pre, ψ_s(Y)·(k + 1))`; `step_lb_succ0`: for `Y = 0`, `k` copies suffice,
- `omega_lb_succ`: `fsD(ω^(B + ψ_s(Y + 1)), k) ≤ ω^(B + ψ_s(Y)·(k + 1))`.

Relations: `RO η a a′` for single terms (`a = ψ_s(y)`, `a′ = ψ_{s′}(y′)`, `a ≠ 1`, `fsD(a, η) ≤ a′ ≤ a`, and `η ≠ 0` or the lower bound is strict); `RS η v v′` for sums (`v = B + W`, `v′ = B + Q + W′`, every summand of `Q` in `[W′, W)`, and `RO η W W′`).

Engines: `lb_engine` (the base is the leaf `x`) and `lb_engine_gen` (a scope `X ≤ x` and sets of base calls `Bo`, `Bv`): if the relation holds at the base calls, the other calls of the dependency set keep their equations, and every call of the set has exactly one dependency in the set, then the relation holds at every call of the set.

Lean: `V3LBTerm.lean` (`step_lb`, `step_ub`, `omega_lb`, `step_lb_strict`, `omega_lb_strict`), `V3LBSucc.lean` (`step_lb_succ`, `step_lb_succ0`, `omega_lb_succ`), `V3LBEngine.lean` (`RO`, `RS`, `lb_engine`), `V3LBEngineG.lean` (`lb_engine_gen`)

## Tree

No children. This lemma is a leaf.

## Points

- Proved without hypotheses. Used by `lb-t1` and `lb-t0`.
- Both engines are stated with the dependency set `DepX M x b i` (the calls that reach `o(x)`) and the glued valuation `glueQ`. For `t = 2` this is too narrow: see `../lb-t2/engine-on-call-set`.
- Hypotheses of `lb_engine_gen`: `hBo`, `hBv` (the relation at the bases), `hEo`, `hEv` (the equation of a non-base call is unchanged), `hOS`, `hVS` (shape: exactly one dependency in the set), `hSo`, `hSv`, `hScO` (for counted children only), `hScU`, `hScB`, `hLeaf` (three alternatives for the leaf-parent frame).
- Brute-force tests: `tmp/claude/lb/terms.py` (standard form, `fsD`, generators), `test_L1.py`, `test_L1m.py`, `test_L1n.py` (no upper bound: false), `test_L1z.py`, `test_L2.py`, `test_L2z.py`, `test_succ.py`. `test_succ.py` passed at sizes (4, 3, 4); the run at (5, 4, 5) did not finish in the time limit.
- In the Python model, `count` must be the number of summands, as in Lean. A version that counted the trailing ones gave wrong test results once.
- `k + 1` copies are needed in `step_lb_succ`: with a trigger and no low part in `Y`, the first copy is absorbed.
