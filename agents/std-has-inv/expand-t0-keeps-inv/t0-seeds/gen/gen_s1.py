"""Generate Ytosk/lean/Ytosk/V3AT0S1.lean (2026-11-15, agent T0): the node S1 of T0SeedsN at every StepCtx3 matrix,
from the drop conclusion with PV2 / WCS2.  Copies of existing lemmas with WCS replaced by WCS2:
  V3T0ArgB.weak_seed, V3T0ArgB.t0_S1AW_node, V3T0BadNode.s1_core_weakG, V3T0BadNode.weak_seed_hiG,
  V3T0BadNode.t0_S1AW_nodeHi, V3T0BadSeed.t0NCtx_of, V3T0BadNode.t0_S1N_cnt.
usage: python3 gen_s1.py > ../draft_V3AT0S1.lean"""
import re
D = '/home/koteitan/proofs/trio/Ytosk/lean/Ytosk/'
def lines(f, a, b):
    L = open(D + f).read().split('\n')
    return '\n'.join(L[a - 1:b])
out = []
out.append('''/-
**The node S1 of the `t = 0` seeds at every step, from the drop conclusion with `PV2`（2026-11-15、agents/…/t0-seeds）。**

`T0SeedsN` の S1（`r` が `g = P_0(r)` の数える子のとき、`o_N(g) = ψ_{v(g)}(X′)` は標準形、`ψ_{v(g)}(X′) ◁ ψ_{v(g)}(X) = o_M(g)`、
すべての `U` で `RClaimU U ρ σ g`）を、帰納法の段の文脈 `StepCtx3 M ρ rk` だけから証明する（`t0_S1_step`）。
未証明の補題は使わない: 落とす補題の結論 `DropV3`（`PO`・`PV2`）と 1 列落としの `Inv3V3` は `StepCtx3` の欄。

- 旧の証明 `t0_S1N_cnt`（V3T0BadNode）は `PV`（成分の条件 `WCS`: `g < Ω_1`）を使っていた。今の落とす補題の結論は
  `PV2`（`WCS2`: `g ≤ ψ_{w′}(0)`）。`WCS2` で通るように写した: `weak_seed2`・`t0_S1AW_node2`（`v(r) ≤ v(g)` の弱い葉）、
  `s1_core_weakG2`・`weak_seed_hiG2`・`t0_S1AW_nodeHi2`（`v(r) > v(g)` の弱い葉）。成分は `w′` より小さい項なので
  `g ≤ ψ_{w′}(0)` から `g < ψ_{w′}(0)` が出る（`comp_lt_psi`）。
- `t0NCtx2`: `N = M[n]` の任意の評価 `σ` の文脈 `T0NCtx`（V3T0BadSeed）を `T0DropF2` から（`t0NCtx_of` の写し）。
- `t0_S1_core`: `Inv3C`・`T0DropF2` から S1（`t0_S1N_cnt` の写し、数える最初の写しの根は `counted_first0G`）。

生成: agents/std-has-inv/expand-t0-keeps-inv/t0-seeds/gen/gen_s1.py
-/
import Ytosk.V3T0CarrierV3
import Ytosk.V3T0BadS2
import Ytosk.V3T0BadCnt
import Ytosk.WfDrL4

namespace Ytosk.AT0

open T Ytosk Ytosk.V3Main Ytosk.T0ArgB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A component of `w` is not `ψ_w(0)` (it is smaller in size). -/
theorem comp_ne_psi {u w g : T} (hg : g ∈ comps u w) : g ≠ psi w z z := by
  intro h
  have h1 := size_comps hg
  have h2 := size_sub_lt w z z
  rw [h] at h1
  omega

/-- A component of `w` below or equal to `ψ_w(0)` is strictly below it. -/
theorem comp_lt_psi {u w g : T} (hg : g ∈ comps u w) (h : g ≤ psi w z z) : g < psi w z z :=
  lt_of_le_of_ne h (comp_ne_psi hg)
''')
def W2(txt):
    return re.sub(r'\bWCS (?=[(a-zA-Z_])', 'WCS2 ', txt)
# 1. weak_seed2
t = lines('V3T0ArgB.lean', 50, 108)
t = W2(t).replace('theorem weak_seed ', 'theorem weak_seed2 ').replace('s1_core_weak hm', 's1_core_weak2 hm')
out.append(t)
# 2. t0_S1AW_node2
t = lines('V3T0ArgB.lean', 173, 356)
t = W2(t).replace('theorem t0_S1AW_node ', 'theorem t0_S1AW_node2 ').replace('weak_seed hm', 'weak_seed2 hm')
out.append(t)
# 3. s1_core_weakG2
t = lines('V3T0BadNode.lean', 183, 223)
t = W2(t).replace('theorem s1_core_weakG ', 'theorem s1_core_weakG2 ').replace('s1_core_weak h1', 's1_core_weak2 h1')
t = t.replace('self_small_weakA hWC hW.2.1 u hu g hg', 'self_small_weakA2 hWC u hu g hg')
out.append(t)
# 4. weak_seed_hiG2
t = lines('V3T0BadNode.lean', 225, 318)
t = W2(t).replace('theorem weak_seed_hiG ', 'theorem weak_seed_hiG2 ').replace('s1_core_weakG hm', 's1_core_weakG2 hm')
a = '        · exact lt_of_lt_of_le h hOm1'
b = '        · exact lt_of_lt_of_le (comp_lt_psi hg h) hX\'w'
assert t.count(a) == 1
t = t.replace(a, b)
a = '      · exact Or.inl (lt_of_lt_of_le h hOm1)'
b = '      · exact Or.inl (lt_of_lt_of_le (comp_lt_psi hg h) hX\'w)'
assert t.count(a) == 1
t = t.replace(a, b)
out.append(t)
# 5. t0_S1AW_nodeHi2
t = lines('V3T0BadNode.lean', 320, 510)
t = W2(t).replace('theorem t0_S1AW_nodeHi ', 'theorem t0_S1AW_nodeHi2 ').replace('weak_seed_hiG hm', 'weak_seed_hiG2 hm')
out.append(t)
# 6. t0NCtx2
t = lines('V3T0BadSeed.lean', 35, 118)
t = t.replace('theorem t0NCtx_of ', 'theorem t0NCtx2 ').replace('(D : T0DropF M ρ rkM)', '(D : T0DropF2 M ρ rkM)')
t = t.replace('PV M ρ ρ\' k', 'PV2 M ρ ρ\' k').replace('dep_strict0 (by omega)', 'dep_strict02 (by omega)')
out.append(t)
# 7. t0_S1_core
t = lines('V3T0BadNode.lean', 541, 578)
t = t.replace('theorem t0_S1N_cnt ', 'theorem t0_S1_core ').replace('(D : T0DropF M ρ rk)', '(D : T0DropF2 M ρ rk)')
t = t.replace('t0NCtx_of I D', 't0NCtx2 I D').replace('t0_shape3C hM hS I D', 't0_shape3C2 hM hS I D')
t = t.replace('po_lhd_or_weak I.cons', 'po_lhd_or_weak2 I.cons')
a = '''  · exact t0_S1N_of hlen hL hp (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg K.C1
      K.GT K.offD K.σmid K.σlast (Or.inr ⟨hw, fun hc => hcN g hg hc (fun _ hu => absurd hva
        (not_le.mpr (v_par0_lt_of_upg_prev I.r0p I.cons I.good I.rank (by omega) hg hu))), fun _ => hva⟩)
      K.y' hLast hvch hG0 hcnt'''
b = '''  · have hσvg : σ.v g = ρ.v g := (K.offD g hgr).2 (fun hd =>
      uncnt_of_depv hx I.r0p I.z2 I.sd I.z1 I.uat I.uab hx2 hp (by omega) hd hrg hcnt)
    exact t0_S1AW_node2 hlen hL hp (by omega) I.r0p I.z2 I.sd I.z1 I.uat I.uab he1 hx2 hn2 I.cons I.good hCN hg
      hcnt (fun c hc hd => (K.offD c hc).1 hd) hσvg K.σmid K.σlast (hLast hcnt) hw K.y' K.C1 K.GT
      (hcN g hg hcnt (fun _ hu => absurd hva
        (not_le.mpr (v_par0_lt_of_upg_prev I.r0p I.cons I.good I.rank (by omega) hg hu)))) hva'''
assert t.count(a) == 1
t = t.replace(a, b)
t = t.replace('exact t0_S1AW_nodeHi hlen', 'exact t0_S1AW_nodeHi2 hlen')
out.append(t)
out.append('''
/-- **The node S1 of `T0SeedsN` at a step of the induction**: no open lemma is used. -/
theorem t0_S1_step {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (hL : 0 < L) (hp : par M 0 (r + L) = some r)
    (he1 : entry M 1 (r + L) = 0) {n : Nat} (hn2 : 2 ≤ n) {σ : Valn}
    (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) :
    ∀ g, par M 0 r = some g → Counted M g r → ∃ X X', ρ.o g = psi (ρ.v g) X z ∧ σ.o g = psi (ρ.v g) X' z ∧
      isOT (psi (ρ.v g) X' z) = true ∧ Lhd z (psi (ρ.v g) X' z) (psi (ρ.v g) X z) ∧
      ∀ U : T → Prop, RClaimU U ρ σ g := by
  have IC := coreC C.S C.I
  have D := C.drop (show 2 ≤ M.length from by omega)
  have I1 := C.pre (r + L) (by omega) (by omega)
  have hVT : ValInv (M.take (r + L)) (drop1 M (r + L) rk) :=
    ⟨I1.good, I1.vs, I1.fc, I1.fo, I1.kd, I1.td⟩
  have hDC : T0DropF2 M ρ rk := by
    refine ⟨D.1, ?_⟩
    rwa [show M.length - 1 = r + L from by omega]
  exact t0_S1_core C.std C.ne IC hDC hlen hL hp he1 hn2 hCN
    (fun g hg hc hno => counted_first0G hlen hL hp hn2 C.S.r0p C.S.z2 C.S.sibDec C.S.z1c C.S.uab
      (C.S.r12 _ he1) hg hc hno)

end Ytosk.AT0

#print axioms Ytosk.AT0.t0_S1_step
''')
print('\n\n'.join(out))
