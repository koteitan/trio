"""Generate Ytosk/lean/Ytosk/V3AT0EngK.lean (2026-11-15, agent T0): the rank-bounded copy of the dependency engine
`t0_dep_otSU0` (V3T0DepAbsUOT.lean).  The absorption input `hAbsX` is asked only at the bump-type columns whose
`v` call has rank at most `K0`, and the conclusion is given for the calls of rank at most `K0`.
The proof text is unchanged except for the statement, the bound in the rank induction, and the one use of `hAbsX`.
usage: python3 gen_engk.py > draft_V3AT0EngK.lean"""
D = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
def lines(f, a, b):
    L = open(D + f).read().split('\n')
    return '\n'.join(L[a - 1:b])
def rep(t, a, b, cnt=1):
    assert t.count(a) == cnt, (a, t.count(a))
    return t.replace(a, b)
t = lines('V3T0DepAbsUOT.lean', 9, 756)
t = rep(t, "theorem t0_dep_otSU0 {g : Nat} (hg : par M 0 r = some g) {rk : Bool → Nat → Nat} (hRM : Rk M rk)",
        "theorem t0_dep_otSU0K {g : Nat} (hg : par M 0 r = some g) {rk : Bool → Nat → Nat} (hRM : Rk M rk)\n    {K0 : Nat}")
t = rep(t, "    (hAbsX : ∀ i, i < r → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 → AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ Bd i)",
        "    (hAbsX : ∀ i, i < r → rk false i ≤ K0 → entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →\n      AbsAt M (TRIO.gexp M r L 0 0 n) ρ σ i ∨ Bd i)")
t = rep(t, "    ∀ b i, i < r → isOT (valB σ b i) = true ∧\n      (DepX M (r + L) b i → PX M Bd ρ σ b i) ∧",
        "    ∀ b i, rk b i ≤ K0 → i < r → isOT (valB σ b i) = true ∧\n      (DepX M (r + L) b i → PX M Bd ρ σ b i) ∧")
t = rep(t, "  have key : ∀ K, ∀ b i, rk b i ≤ K → i < r →", "  have key : ∀ K, K ≤ K0 → ∀ b i, rk b i ≤ K → i < r →")
t = rep(t, "    | _ K ih =>\n      intro b i hK hi\n",
        "    | _ K ih =>\n      intro hKK0 b i hK hi\n      replace ih := fun K' (hK' : K' < K) => ih K' hK' (le_trans (le_of_lt hK') hKK0)\n")
t = rep(t, "(hAbsX i hi h1 h2).resolve_left hA", "(hAbsX i hi (le_trans hK hKK0) h1 h2).resolve_left hA")
t = rep(t, "  intro b i hi\n  exact key _ b i (le_refl _) hi", "  intro b i hbK hi\n  exact key _ hbK b i (le_refl _) hi")
print('''/-
**The dependency engine of `t = 0` with a bound on the rank（2026-11-15、agents/…/t0-absorb）。**

`t0_dep_otSU0`（V3T0DepAbsUOT）の写し。吸収の入力 `hAbsX`（`AbsAt M N i` か悪い列）を、`v` の呼び出しの順位が `K0` 以下の
bump 型の列でだけ求め、結論（標準形・`PX`・`RClaimU`・`REr`）を順位 `K0` 以下の呼び出しについて出す。
証明の本文は、主張・順位の帰納法の上界・`hAbsX` を使う 1 か所を除いて元のまま。

使い道: 列 `i` での吸収 `AbsAt M N i` を、`i` より順位の低い呼び出しの結論から出す帰納法（V3AT0AbsStrat）。
元のエンジンはすべての列の `hAbsX` を一度に仮定するので、その帰納法には使えない。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-absorb/gen_engk.py
-/
import Ytosk.V3T0DepAbsUOT
import Ytosk.V3AT0StepMono

namespace Ytosk.AT0
open T Ytosk Ytosk.WfAbsW Ytosk.WfT2X
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
''')
print(t)
print('''
end Ytosk.AT0

#print axioms Ytosk.AT0.t0_dep_otSU0K''')
