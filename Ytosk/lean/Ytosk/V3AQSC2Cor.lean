/-
**Corollaries of the chain engine of the case C2 at the last counted child of `r` (agent QS, 2026-11-15).**

`c0` is the last counted child of `r` in `M`, `N = M[n]`, `σ` a valuation of `N` with `Good3`. Without any open
lemma of the tree:
- `c2_last_oRel`: `o_N(c0) ≤ o_M(c0)`, and a nonzero argument of `o_N(c0)` has the subscript of `o_M(c0)` and is at
  most its argument;
- `c2_last_v`: `v_N(c0) = v_M(c0)`, or `v_N(c0) ≤ v_M(c0)` and `c0` is topped and has no counted child (so
  `o(c0) = ψ_{v(c0)}(0)` on both sides).
These are the `≤` forms of `C2LastShape` and `C2LastV` (`V3AC2Root.lean`), which are stated with `◁`.
-/
import Ytosk.V3AQSC2Chain

namespace Ytosk.AQS
open T Classical Ytosk Ytosk.V3Main Ytosk.V3Main.SeedPF Ytosk.WfExQ1 Ytosk.WfExQ2 Ytosk.WfAbsW Ytosk.WfT2X

/-- The last counted child of `r` is before `q`, and its `o` has a rank below that of `o(r)`. -/
theorem c2_last_facts {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {Lc0 : List Nat} {c0 : Nat} (hT : CL M r = Lc0 ++ [c0]) :
    c0 < q ∧ c0 < M.length ∧ rk true c0 < rk true r := by
  have hpq := par0_q_t2 hM hS I hlen hr hq hqr
  have hrq : r < q := par_lt M 0 _ _ hpq
  have hqx : q < r + L := par_lt M 0 _ _ hq
  have hrM : r < M.length := by omega
  have hc0CL : c0 ∈ CL M r := by rw [hT]; simp
  have hc0c := cl_mem_children hc0CL
  have hc0M : c0 < M.length := (mem_children hc0c).2
  have hc0cnt : Counted M r c0 := by simpa using (List.mem_filter.mp hc0CL).2
  have hc0qne : c0 ≠ q := by
    intro heq
    exact hncl ⟨Lc0, by rw [← heq]; exact hT⟩
  have hxr : r + L ∉ children M r := by
    intro hc
    have hp := (mem_children_iff.mp hc).2
    rw [hq] at hp
    exact hqr (Option.some.inj hp)
  have hmax : ∀ d ∈ children M r, d ≤ q := by
    intro d hd
    by_contra hlt
    have hdM := (mem_children hd).2
    have hdx : d ≠ r + L := fun heq => hxr (heq ▸ hd)
    have hpd := (mem_children_iff.mp hd).2
    have h1 := ((par0_spec M).mp hpd).2.2 q (by omega) (by omega)
    have h2' := ((par0_spec M).mp hq).2.1
    have h3 := ((par0_spec M).mp hq).2.2 d (by omega) (by omega)
    omega
  exact ⟨lt_of_le_of_ne (hmax c0 hc0c) hc0qne, hc0M, (I.rank r hrM).2.1 c0 hc0c hc0cnt.1 hc0cnt.2⟩

/-- **`o_N(c0) ≤ o_M(c0)`, and a nonzero argument keeps its subscript and does not grow.** -/
theorem c2_last_oRel {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {Lc0 : List Nat} {c0 : Nat} (hT : CL M r = Lc0 ++ [c0]) : ORel σ ρ c0 := by
  obtain ⟨hc0q, hc0M, hrk⟩ := c2_last_facts hM hS I hlen hr hq hqr hncl hT
  by_cases hD : DepS M (SC2 M q r) true c0
  · exact (c2_chain hM hS I hz h2 hlen hr hq hqr hn hCN hGN true c0 hD hc0q hrk).2.2.2 rfl
  · have he := ((C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN) c0 hc0M).1 hD
    unfold ORel
    rw [he]
    exact ⟨le_refl _, fun s y hsy _ => ⟨y, hsy, le_refl _⟩⟩

/-- **`v_N(c0) = v_M(c0)`, or `v_N(c0) ≤ v_M(c0)` at a topped `c0` without counted children.** -/
theorem c2_last_v {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat}
    (hM : Std M) (hS : M ≠ SRO) (I : Inv3W M ρ rk)
    (hz : col M (M.length - 1) ≠ (0, 0, 0)) (h2 : TRIO.srow M (M.length - 1) = 2)
    {r L q : Nat} (hlen : r + L + 1 = M.length) (hr : par M 2 (r + L) = some r)
    (hq : par M 0 (r + L) = some q) (hqr : q ≠ r) (hncl : ¬ ∃ Lc, CL M r = Lc ++ [q])
    {n : Nat} (hn : 2 ≤ n) {σ : Valn} (hCN : Cons (G2 M r L n) σ) (hGN : Good3 (G2 M r L n) σ)
    {Lc0 : List Nat} {c0 : Nat} (hT : CL M r = Lc0 ++ [c0]) :
    σ.v c0 = ρ.v c0 ∨ (σ.v c0 ≤ ρ.v c0 ∧ topped M c0 = true ∧ CL M c0 = []) := by
  obtain ⟨hc0q, hc0M, hrk⟩ := c2_last_facts hM hS I hlen hr hq hqr hncl hT
  by_cases hD : DepS M (SC2 M q r) false c0
  · have hrkv := (I.rank c0 hc0M).1
    obtain ⟨hle, htop⟩ :=
      (c2_chain hM hS I hz h2 hlen hr hq hqr hn hCN hGN false c0 hD hc0q (by omega)).2.2.1 rfl
    exact Or.inr ⟨hle, htop, cl_nil_of_topped I.r0p I.z2 I.sd I.z1 I.be htop⟩
  · exact Or.inl (((C_dep_agree hM hS I hz h2 hlen hr hq hqr hn hCN) c0 hc0M).2 hD)

#print axioms c2_last_oRel
#print axioms c2_last_v

end Ytosk.AQS
