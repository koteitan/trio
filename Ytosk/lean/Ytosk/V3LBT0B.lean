/-
**t = 0 の v の基（`r` が `g` の bump の子）。2026-11-15。**

`M` では `v(g) = V + ω^{P0 + ω^{G0+1}}`（`G0` = `r` の子（`x` 以外）の `o` の和、最後の加数 `ω^{G0+1}` が `r` の bump の項）。
`N = gexp M r L 0 0 n`（`n = k + 2`）では `r` と写しの根がすべて `g` の bump の子で、
`v_N(g) = V + ω^{P0 + ω^{G0}·(n−1) + O'}`（`O'` は最後の写しの bump の項）。

- `sumN_replicate_ge`（項）: `Bp ++ O·j ≤ sumN(Lb ++ [O]^j)`。
- `bumpB_lb`（項）: `fsD(ω^{P0 + ω^{G0+1}}, k) < ω^{S1 + O'}`（`S1 = sumN(Lb ++ [ω^{G0}]^{k+1})`）。`omega_lb_succ` と ω の単調性。
- `t0_base_B`: `RS (natT k) (ρ.v g) (σ.v g)`。上界は仮定（順序保存の残り T0SeedsN の S2 から来る）。

`N` での bump の項の計算は V3T0M.lean の `t0_core` の S2 の部分（`hcopy`・`hbF`・`hbroot`）と同じ。
-/
import Ytosk.V3LBT0Main

namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1

/-- `Bp ++ O·j` is below the sum of `Lb` followed by `j` copies of the single `O`. -/
theorem sumN_replicate_ge {Lb : List T} (hL : ∀ t ∈ Lb, isOT t = true) {sO bO Bp : T}
    (hO : isOT (psi sO bO z) = true) (hBp : Bp ≤ sumN Lb) (hBpot : isOT Bp = true)
    (hBge : ∀ q ∈ summands Bp, ¬ q < psi sO bO z) :
    ∀ j, isOT (app Bp (mulT (psi sO bO z) j)) = true ∧
      app Bp (mulT (psi sO bO z) j) ≤ sumN (Lb ++ List.replicate j (psi sO bO z))
  | 0 => by
    simp only [mulT, app_z_right, List.replicate_zero, List.append_nil]
    exact ⟨hBpot, hBp⟩
  | j + 1 => by
    obtain ⟨ih1, ih2⟩ := sumN_replicate_ge hL hO hBp hBpot hBge j
    have hSot : isOT (sumN (Lb ++ List.replicate j (psi sO bO z))) = true := isOT_sumN _ (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hL t h
      · rw [(List.mem_replicate.mp h).2]; exact hO)
    have hstep : add (app Bp (mulT (psi sO bO z) j)) (psi sO bO z) = app Bp (mulT (psi sO bO z) (j + 1)) := by
      rw [add_app_hi (mulT (psi sO bO z) j) hBge, add_mulT]
    refine ⟨by rw [← hstep]; exact isOT_add ih1 hO, ?_⟩
    rw [List.replicate_succ', ← List.append_assoc, sumN_snoc, sf_ot (isOT_add hSot hO), ← hstep]
    exact add_le_add_right (psi sO bO z) hSot hO ih2

/-- **The bump term when the last bump child loses the leaf `x` and is copied**: strict lower bound and the
shape of the old term. -/
theorem bumpB_lb (k : Nat) {Lb : List T} (hL : ∀ t ∈ Lb, isOT t = true) {G0 O' : T}
    (hG0 : isOT G0 = true) (hO' : Single O') :
    fsD (omega (add (sumN Lb) (omega (app G0 one)))) (natT k) <
      omega (add (sumN (Lb ++ List.replicate (k + 1) (omega G0))) O') ∧
    ∃ σ β, omega (add (sumN Lb) (omega (app G0 one))) = psi σ β z ∧ isSucc β = false := by
  obtain ⟨sO, bO, hOf, hXf⟩ := omega_succ_form hG0
  have hXot : isOT (psi sO (app bO one) z) = true := by
    rw [← hXf]; exact isOT_omega (by have := isOT_succ hG0; simpa [succ] using this)
  have hOot : isOT (psi sO bO z) = true := by rw [← hOf]; exact isOT_omega hG0
  have hP0ot : isOT (sumN Lb) = true := isOT_sumN _ hL
  rw [hOf, hXf]
  obtain ⟨Bp, Xr, hb, hXr, he, hBge⟩ := add_prefix_ge sO (app bO one) (sumN Lb)
  have hBpot : isOT Bp = true := by rw [hb] at hP0ot; exact isOT_app_left hP0ot
  have hBgeO : ∀ q ∈ summands Bp, ¬ q < psi sO bO z := fun q hq hq' =>
    absurd (lt_of_le_of_lt (hBge q hq) (lt_trans hq' (psi_lt_succ_arg sO bO))) (lt_irrefl _)
  obtain ⟨hc1, hc2⟩ := sumN_replicate_ge hL hOot (by rw [hb]; exact le_app_self _ _) hBpot hBgeO (k + 1)
  have hXapp : isOT (app Bp (psi sO (app bO one) z)) = true := by
    rw [← he]; exact isOT_add hP0ot hXot
  have hS1ot : isOT (sumN (Lb ++ List.replicate (k + 1) (psi sO bO z))) = true :=
    isOT_sumN _ (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hL t h
      · rw [(List.mem_replicate.mp h).2]; exact hOot)
  obtain ⟨hO'ot, s', y', rfl⟩ := hO'
  have hS'ot := isOT_add hS1ot hO'ot
  rw [he]
  refine ⟨?_, omega_arg_not_succ_succ hXapp⟩
  have h1 := omega_lb_succ k hXapp hc1
  have h2 := omega_le_omegaO hc1 hS1ot hc2
  have h3 := omega_lt_omega hS1ot hS'ot (lt_add_principal s' y' _)
  exact lt_of_le_of_lt (le_trans h1 h2) h3

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (hR12 : R12 M) (hBE : BumpE2 M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE he1 he2 hn2 hC hG hCN hGN

/-- **The `v` base at `g` when `r` is a bump child of `g`.** -/
theorem t0_base_B {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hmidO : ∀ k' q, k' + 1 < n → 0 < q → q < L → σ.o (r + (k' * L + q)) = ρ.o (r + q))
    {g : Nat} (hg : par M 0 r = some g) (hjb : col M r = bump M g) (hUB : σ.v g < ρ.v g) :
    RS (natT k) (ρ.v g) (σ.v g) := by
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hgr : g < r := par_lt M 0 r g hg
  have hgM : g < M.length := by omega
  have hgN : g < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hrg : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hxr : r + L ∈ children M r := mem_children_iff.mpr ⟨by omega, hp⟩
  have h2 : entry M 2 g = 1 := hBE g r hrg hjb
  have h1 : entry M 1 g ≠ 0 := by intro h; have := hR12 g h; omega
  have hgD : DepX M (r + L) false g := DepX.vbump h1 (by omega) hrg hjb hxr DepX.leaf
  obtain ⟨_, hpnd, hcase⟩ := dv_shape hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hgD
  rcases hcase with ⟨h2', _⟩ | ⟨_, Lb0, Kb, j', k', hch, _, hchj, _, hKnd, hLnd⟩
  · omega
  set F := (children M g).filter (fun d => decide (d < r)) with hFdef
  have hchM : children M g = F ++ [r] := children_g_last hlen hL hp hg
  have hLbF : Lb0 = F := by
    have h := hch.symm.trans hchM
    exact (List.append_inj' h rfl).1
  rw [hLbF] at hLnd
  -- the children of `r` before `x`
  set G0 := sumN ((children (M.take (r + L)) r).map ρ.o) with hG0
  have hG0ot : isOT G0 = true := isOT_sumN _ (fun t ht => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    rw [children_take, List.mem_filter] at hc
    exact hG.ot_o c (mem_children hc.1).2)
  have hbr : bumpTerm M ρ g r = omega (app G0 one) := by
    unfold bumpTerm
    rw [if_pos hjb]
    rw [children_split_x (x := r + L) hlen hxr, List.map_append, List.map_singleton,
      o_x_one hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG, sumN_snoc,
      ← children_take, ← hG0, sf_ot (isOT_add hG0ot rfl), add_one_eq_app]
  -- the children of `g` in `N`
  set f : Nat → Nat := fun k => r + k * L with hfdef
  have hchN : children (TRIO.gexp M r L 0 0 n) g = F ++ (List.range n).map f := by
    rw [children_g0 hlen hL hp hn hg, hchM, List.append_assoc]
    congr 1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [hfdef]
  have hcopy : ∀ k', k' < n → bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + k' * L) =
      omega (sumN (((children M r).filter (fun c => decide (c < r + L))).map
        (σ.o ∘ shk r (k' * L)))) := by
    intro k' hk'
    have hcolk : col (TRIO.gexp M r L 0 0 n) (r + k' * L) = bump (TRIO.gexp M r L 0 0 n) g := by
      rw [col_root0 hlen hL hp hn hk', bump_pre0 hlen hL hp hn (by omega)]; exact hjb
    unfold bumpTerm
    rw [if_pos hcolk]
    have hch0 := children_copy0 hlen hL hp hn (k := k') (q := 0) hk' hL
    rw [Nat.add_zero, Nat.add_zero] at hch0
    rw [hch0, List.map_map]
  have hbF : ∀ d ∈ F, bumpTerm (TRIO.gexp M r L 0 0 n) σ g d = bumpTerm M ρ g d := by
    intro d hdF
    have hdM : d ∈ children M g := (List.mem_filter.mp hdF).1
    have hdr : d < r := by simpa using (List.mem_filter.mp hdF).2
    have hdg : par M 0 r ≠ some d := by
      intro h'; rw [hg] at h'; cases h'; have := (mem_children hdM).1; omega
    apply bumpTerm_eq_of
    · rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
    · intro _
      rw [children_pre0 hlen hL hp hn hdr hdg]
      apply List.map_congr_left
      intro e he
      have her := children_lt_r hlen hL hp hdr hdg he
      exact (hoffD e her).1 (hLnd d hdF e he).2
  have hbroot : ∀ k', k' + 1 < n → bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + k' * L) = omega G0 := by
    intro k' hkn
    rw [hcopy k' (by omega), hG0, children_take]
    congr 1; congr 1
    apply List.map_congr_left
    intro c hc
    rw [List.mem_filter] at hc
    have hcgt := (mem_children hc.1).1
    have hcx : c < r + L := by simpa using hc.2
    obtain ⟨q', rfl⟩ : ∃ q', c = r + q' := ⟨c - r, by omega⟩
    simp only [Function.comp]
    rw [shk_B]
    exact hmidO k' q' hkn (by omega) (by omega)
  set Lb := F.map (bumpTerm M ρ g) with hLb
  set O' := bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + (n - 1) * L) with hO'def
  have hO'S : Single O' := by
    rw [hO'def, hcopy (n - 1) (by omega)]
    apply single_omega
    apply isOT_sumN
    intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    simp only [Function.comp]
    apply hGN.ot_o
    rw [List.mem_filter] at hc
    have hcx : c < r + L := by simpa using hc.2
    have hcgt := (mem_children hc.1).1
    rw [hlN]; unfold shk; rw [if_pos (by omega)]
    have : (n - 1) * L + L = n * L := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hmapM : (children M g).map (bumpTerm M ρ g) = Lb ++ [omega (app G0 one)] := by
    rw [hchM, List.map_append, List.map_singleton, hbr]
  have hmapN : (children (TRIO.gexp M r L 0 0 n) g).map (bumpTerm (TRIO.gexp M r L 0 0 n) σ g) =
      Lb ++ (List.replicate (n - 1) (omega G0) ++ [O']) := by
    rw [hchN, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro d hd
      exact hbF d hd
    · have hr : List.range n = List.range (n - 1) ++ [n - 1] := by
        rw [← List.range_succ]; congr 1; omega
      rw [hr, List.map_append]
      congr 1
      · rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hb
        exact hbroot k' (by have := List.mem_range.mp hk'; omega)
  -- the `v` values
  set V := vOpt ρ (par M 1 g) with hVdef
  have hVot : isOT V = true := vOpt_ot hG hgM
  have hV : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 g) = V := by
    rw [par1_pre0 hlen hL hp hn hgr, hVdef]
    cases hpp : par M 1 g with
    | none => rfl
    | some m =>
      have := par_lt M 1 g m hpp
      exact (hoffD m (by omega)).2 (hpnd m hpp)
  have hLbot : ∀ t ∈ (one :: Lb), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG g d
  obtain ⟨hlb, σ1, β, hσ1, hβ⟩ := bumpB_lb k hLbot hG0ot hO'S
  have hOot : isOT (omega G0) = true := isOT_omega hG0ot
  have hXot : isOT (omega (app G0 one)) = true :=
    isOT_omega (by have := isOT_succ hG0ot; simpa [succ] using this)
  have hP0ot : isOT (sumN (one :: Lb)) = true := isOT_sumN _ hLbot
  have hS1ot : isOT (sumN ((one :: Lb) ++ List.replicate (k + 1) (omega G0))) = true :=
    isOT_sumN _ (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hLbot t h
      · rw [(List.mem_replicate.mp h).2]; exact hOot)
  have eρ : ρ.v g = add V (omega (add (sumN (one :: Lb)) (omega (app G0 one)))) := by
    rw [(hC g hgM).2]
    unfold vRhs
    rw [if_neg h1, if_neg (by omega), hmapM, ← List.cons_append, sumN_snoc,
      sf_ot (isOT_add hP0ot hXot), ← hVdef,
      sf_ot (isOT_add hVot (isOT_omega (isOT_add hP0ot hXot)))]
  have eσ : σ.v g = add V (omega (add (sumN ((one :: Lb) ++ List.replicate (k + 1) (omega G0))) O')) := by
    rw [(hCN g hgN).2]
    unfold vRhs
    rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg (by omega),
      hV, hmapN, show n - 1 = k + 1 by omega, ← List.cons_append, ← List.append_assoc, sumN_snoc,
      sf_ot (isOT_add hS1ot hO'S.1),
      sf_ot (isOT_add hVot (isOT_omega (isOT_add hS1ot hO'S.1)))]
  -- the sandwich at the bump term
  obtain ⟨σ2, β2, hσ2⟩ := omega_psi_form (add (sumN ((one :: Lb) ++ List.replicate (k + 1) (omega G0))) O')
  have hW'ot := isOT_omega (isOT_add hS1ot hO'S.1)
  have hWot := isOT_omega (isOT_add hP0ot hXot)
  have hle : omega (add (sumN ((one :: Lb) ++ List.replicate (k + 1) (omega G0))) O') ≤
      omega (add (sumN (one :: Lb)) (omega (app G0 one))) := by
    by_contra hcon
    have hlt := lt_of_not_ge hcon
    have := add_lt_add_left V hlt
    rw [← eρ, ← eσ] at this
    exact absurd (lt_trans this hUB) (lt_irrefl _)
  have hRO : RO (natT k) (omega (add (sumN (one :: Lb)) (omega (app G0 one))))
      (omega (add (sumN ((one :: Lb) ++ List.replicate (k + 1) (omega G0))) O')) := by
    refine ⟨σ1, β, σ2, β2, hσ1, hσ2, hWot, hW'ot, hβ, ?_, le_of_lt hlb, hle, Or.inr hlb⟩
    apply omega_ne_one
    intro h0
    have := isOT_add hP0ot hXot
    obtain ⟨sO, bO, hOf, hXf⟩ := omega_succ_form hG0ot
    rw [hXf] at h0
    have h1' := lt_add_principal sO (app bO one) (sumN (one :: Lb))
    rw [h0] at h1'
    exact T.not_lt_z _ h1'
  rw [hσ1] at hle
  obtain ⟨B, Q, hB, hB', hQ⟩ := add_exchangeQ hVot ⟨hW'ot, σ2, β2, hσ2⟩ hle
  refine ⟨B, Q, _, _, ?_, ?_, ?_, hRO⟩
  · rw [eρ, hσ1]; exact hB
  · rw [eσ]; exact hB'
  · rw [hσ1]; exact hQ

end

end Ytosk.LB

#print axioms Ytosk.LB.t0_base_B
