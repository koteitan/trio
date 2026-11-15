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

/-- **One `ω` layer over a last summand with a successor argument that is copied**: strict lower bound and the
shape of the old term (`bumpB_lb` for an arbitrary pair `ψ_s(b)`, `ψ_s(b+1)`). -/
theorem succ_layer_lb (k : Nat) {Lb : List T} (hL : ∀ t ∈ Lb, isOT t = true) {sO bO O' : T}
    (hXot : isOT (psi sO (app bO one) z) = true) (hOot : isOT (psi sO bO z) = true) (hO' : Single O') :
    fsD (omega (add (sumN Lb) (psi sO (app bO one) z))) (natT k) <
      omega (add (sumN (Lb ++ List.replicate (k + 1) (psi sO bO z))) O') ∧
    ∃ σ β, omega (add (sumN Lb) (psi sO (app bO one) z)) = psi σ β z ∧ isSucc β = false := by
  have hP0ot : isOT (sumN Lb) = true := isOT_sumN _ hL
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

/-- **The `v` base at `p` when `g = P_0(r)` is a bump child of `p`.** -/
theorem t0_base_P {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hσmid : ∀ k', k' + 1 < n → σ.o (r + k' * L) = omid M r L ρ)
    {g p : Nat} (hg : par M 0 r = some g) (hpg : par M 0 g = some p) (hjb : col M g = bump M p)
    (hUB : σ.v p < ρ.v p) :
    RS (natT k) (ρ.v p) (σ.v p) := by
  have hlN := lenN0 hlen hn (M := M) (L := L)
  have hnL : 2 * L ≤ n * L := Nat.mul_le_mul_right L hn2
  have hgr : g < r := par_lt M 0 r g hg
  have hpgl : p < g := par_lt M 0 g p hpg
  have hpM : p < M.length := by omega
  have hpN : p < (TRIO.gexp M r L 0 0 n).length := by rw [hlN]; omega
  have hgp : g ∈ children M p := mem_children_iff.mpr ⟨by omega, hpg⟩
  have hrc : r ∈ children M g := mem_children_iff.mpr ⟨by omega, hg⟩
  have hDr : DepX M (r + L) true r := depLike_r hlen hL hp he2 (depLike_depX M (r + L))
  have h2 : entry M 2 p = 1 := hBE p g hgp hjb
  have h1 : entry M 1 p ≠ 0 := by intro h; have := hR12 p h; omega
  have hpD : DepX M (r + L) false p := DepX.vbump h1 (by omega) hgp hjb hrc hDr
  obtain ⟨_, hpnd, hcase⟩ := dv_shape hlen hR0 hZ2 hSD hZ1 hUAT hUAB he2 hp (by omega) hpD
  rcases hcase with ⟨h2', _⟩ | ⟨_, Lb0, Kb, j', k', hch, _, hchj, _, hKnd, hLnd⟩
  · omega
  have hjg : j' = g := by
    by_contra hne
    have hgL : g ∈ Lb0 := by
      rw [hch] at hgp
      rcases List.mem_append.mp hgp with h | h
      · exact h
      · simp at h; exact absurd h.symm hne
    exact (hLnd g hgL r hrc).2 hDr
  subst hjg
  set F := (children M j').filter (fun d => decide (d < r)) with hFdef
  have hchM : children M j' = F ++ [r] := children_g_last hlen hL hp hg
  have hKF : Kb = F := (List.append_inj' (hchj.symm.trans hchM) rfl).1
  rw [hKF] at hKnd
  have hLj : ∀ d ∈ Lb0, d < j' :=
    (sib_order (children_sorted M p) (R := []) (by rw [hch])).1
  have hrp : par M 0 r ≠ some p := by rw [hg]; intro h; cases h; omega
  have hchN : children (TRIO.gexp M r L 0 0 n) p = Lb0 ++ [j'] := by
    rw [children_pre0 hlen hL hp hn (by omega) hrp, hch]
  have hbL : ∀ d ∈ Lb0, bumpTerm (TRIO.gexp M r L 0 0 n) σ p d = bumpTerm M ρ p d := by
    intro d hd
    have hdg : par M 0 r ≠ some d := fun h =>
      (hLnd d hd r (mem_children_iff.mpr ⟨by have := hLj d hd; omega, h⟩)).2 hDr
    have hdj := hLj d hd
    apply bumpTerm_eq_of
    · rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]
    · intro _
      rw [children_pre0 hlen hL hp hn (by omega) hdg]
      apply List.map_congr_left
      intro e he
      have her := children_lt_r hlen hL hp (by omega) hdg he
      exact (hoffD e her).1 (hLnd d hd e he).2
  have hchgN : children (TRIO.gexp M r L 0 0 n) j' =
      F ++ (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)) := by
    rw [children_g0 hlen hL hp hn hg, hchM, List.append_assoc]; rfl
  obtain ⟨hor, hom⟩ := o_r_omid hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB he1 he2 hn2 hC hG
  set Y0 := spArg (ρ.v r) z
    (sumN (((children M r).filter (fun c => decide (c < r + L))).map (cnt M ρ r))) with hY0
  have hlastN : r + (n - 1) * L < (TRIO.gexp M r L 0 0 n).length := by
    rw [hlN]
    have : (n - 1) * L + L = n * L := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hmapN : (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)).map σ.o =
      List.replicate (n - 1) (psi (ρ.v r) Y0 z) ++ [σ.o (r + (n - 1) * L)] := by
    have hl : (r :: (List.range (n - 1)).map (fun k => r + (k + 1) * L)) =
        (List.range n).map (fun k => r + k * L) := by
      rw [show n = (n - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel]
      rfl
    rw [hl, show n = (n - 1) + 1 by omega, List.range_succ, List.map_append, List.map_append,
      Nat.add_sub_cancel]
    congr 1
    rw [List.map_map, List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨k'', hk'', rfl⟩ := List.mem_map.mp hb
    simp only [Function.comp]
    rw [hσmid k'' (by have := List.mem_range.mp hk''; omega), hom]
  have hFv : F.map σ.o = F.map ρ.o := List.map_congr_left (fun d hd => by
    have hdr : d < r := by simpa using (List.mem_filter.mp hd).2
    exact (hoffD d hdr).1 (hKnd d hd))
  have hbjM : bumpTerm M ρ p j' = omega (sumN (F.map ρ.o ++ [psi (ρ.v r) (app Y0 one) z])) := by
    unfold bumpTerm; rw [if_pos hjb, hchM, List.map_append, List.map_singleton, hor]
  have hbjN : bumpTerm (TRIO.gexp M r L 0 0 n) σ p j' =
      omega (sumN (F.map ρ.o ++ (List.replicate (n - 1) (psi (ρ.v r) Y0 z) ++ [σ.o (r + (n - 1) * L)]))) := by
    unfold bumpTerm
    rw [if_pos (by rw [col_pre0 hlen hL hp hn (by omega), bump_pre0 hlen hL hp hn (by omega)]; exact hjb),
      hchgN, List.map_append, hmapN, hFv]
  -- the `v` values
  set V := vOpt ρ (par M 1 p) with hVdef
  have hVot : isOT V = true := vOpt_ot hG hpM
  have hV : vOpt σ (par (TRIO.gexp M r L 0 0 n) 1 p) = V := by
    rw [par1_pre0 hlen hL hp hn (by omega), hVdef]
    cases hpp : par M 1 p with
    | none => rfl
    | some m =>
      have := par_lt M 1 p m hpp
      exact (hoffD m (by omega)).2 (hpnd m hpp)
  set Lb := Lb0.map (bumpTerm M ρ p) with hLb
  have hLbot : ∀ t ∈ (one :: Lb), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · rfl
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp ht; exact isOT_bumpTerm hG p d
  have hKvot : ∀ t ∈ F.map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hG.ot_o d (mem_children (List.mem_filter.mp hd).1).2
  have hXot : isOT (psi (ρ.v r) (app Y0 one) z) = true := by rw [← hor]; exact hG.ot_o r (by omega)
  have hOot : isOT (psi (ρ.v r) Y0 z) = true := by
    rw [← hom, ← hσmid 0 (by omega)]
    simpa using hGN.ot_o (r + 0 * L) (by rw [hlN]; omega)
  have ho1S : Single (σ.o (r + (n - 1) * L)) := single_o hCN hGN hlastN
  obtain ⟨hlb, σ1, β, hσ1, hβ⟩ := succ_layer_lb k hKvot hXot hOot ho1S
  -- the inner terms
  set Ti := omega (add (sumN (F.map ρ.o)) (psi (ρ.v r) (app Y0 one) z)) with hTi
  set Ti' := omega (add (sumN (F.map ρ.o ++ List.replicate (k + 1) (psi (ρ.v r) Y0 z)))
    (σ.o (r + (n - 1) * L))) with hTi'
  have hK0ot : isOT (sumN (F.map ρ.o)) = true := isOT_sumN _ hKvot
  have hS1ot : isOT (sumN (F.map ρ.o ++ List.replicate (k + 1) (psi (ρ.v r) Y0 z))) = true :=
    isOT_sumN _ (fun t ht => by
      rcases List.mem_append.mp ht with h | h
      · exact hKvot t h
      · rw [(List.mem_replicate.mp h).2]; exact hOot)
  have hTiot : isOT Ti = true := isOT_omega (isOT_add hK0ot hXot)
  have hTi'ot : isOT Ti' = true := isOT_omega (isOT_add hS1ot ho1S.1)
  have ebM : bumpTerm M ρ p j' = Ti := by
    rw [hbjM, sumN_snoc, sf_ot (isOT_add hK0ot hXot)]
  have ebN : bumpTerm (TRIO.gexp M r L 0 0 n) σ p j' = Ti' := by
    have hrep : List.replicate (n - 1) (psi (ρ.v r) Y0 z) = List.replicate (k + 1) (psi (ρ.v r) Y0 z) := by
      rw [show n - 1 = k + 1 by omega]
    rw [hbjN, hrep, ← List.append_assoc, sumN_snoc, sf_ot (isOT_add hS1ot ho1S.1)]
  have hP0ot : isOT (sumN (one :: Lb)) = true := isOT_sumN _ hLbot
  have eρ : ρ.v p = add V (omega (add (sumN (one :: Lb)) Ti)) := by
    rw [(hC p hpM).2]
    unfold vRhs
    rw [if_neg h1, if_neg (by omega), hch, List.map_append, List.map_singleton, ebM, ← hLb,
      ← List.cons_append, sumN_snoc, sf_ot (isOT_add hP0ot hTiot), ← hVdef,
      sf_ot (isOT_add hVot (isOT_omega (isOT_add hP0ot hTiot)))]
  have hmapNp : (Lb0 ++ [j']).map (bumpTerm (TRIO.gexp M r L 0 0 n) σ p) = Lb ++ [Ti'] := by
    rw [List.map_append, List.map_singleton, ebN, hLb]
    congr 1
    exact List.map_congr_left hbL
  have eσ : σ.v p = add V (omega (add (sumN (one :: Lb)) Ti')) := by
    rw [(hCN p hpN).2]
    unfold vRhs
    rw [entry_pre0 hlen hn 1 (by omega), entry_pre0 hlen hn 2 (by omega), if_neg h1, if_neg (by omega),
      hV, hchN, hmapNp, ← List.cons_append, sumN_snoc, sf_ot (isOT_add hP0ot hTi'ot),
      sf_ot (isOT_add hVot (isOT_omega (isOT_add hP0ot hTi'ot)))]
  -- the upper bound of the inner term from the upper bound of `v(p)`
  have hTlt : Ti' ≤ Ti := by
    by_contra hcon
    have h1' : add (sumN (one :: Lb)) Ti ≤ add (sumN (one :: Lb)) Ti' :=
      add_le_add_left _ (le_of_lt (lt_of_not_ge hcon))
    have h2' := omega_le_omegaO (isOT_add hP0ot hTiot) (isOT_add hP0ot hTi'ot) h1'
    have h3' := add_le_add_left V h2'
    rw [← eρ, ← eσ] at h3'
    exact absurd (lt_of_le_of_lt h3' hUB) (lt_irrefl _)
  obtain ⟨σ2, β2, hσ2⟩ := omega_psi_form (add (sumN (F.map ρ.o ++ List.replicate (k + 1) (psi (ρ.v r) Y0 z)))
    (σ.o (r + (n - 1) * L)))
  have hROT : RO (natT k) Ti Ti' := by
    refine ⟨σ1, β, σ2, β2, hσ1, hσ2, hTiot, hTi'ot, hβ, ?_, le_of_lt hlb, hTlt, Or.inr hlb⟩
    apply omega_ne_one
    intro h0
    have h1' := lt_add_principal (ρ.v r) (app Y0 one) (sumN (F.map ρ.o))
    rw [h0] at h1'
    exact T.not_lt_z _ h1'
  have hROW := RO.omega hP0ot hROT
  obtain ⟨⟨hWot, sW, yW, hWe⟩, ⟨hW'ot, sW', yW', hW'e⟩⟩ := hROW.single
  have hle := hROW.le
  rw [hWe] at hle
  obtain ⟨B, Q, hB, hB', hQ⟩ := add_exchangeQ hVot ⟨hW'ot, sW', yW', hW'e⟩ hle
  refine ⟨B, Q, _, _, ?_, ?_, ?_, hROW⟩
  · rw [eρ, hWe]; exact hB
  · rw [eσ]; exact hB'
  · rw [hWe]; exact hQ

end

/-! ## 2 つの基を仮定から外す -/

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **The facts on the valuation of `N = gexp A r L 0 0 (k + 2)`** (`t = 0`), from `t0_vals`. -/
theorem t0_ctx (hG : HGood3) {A : Mat} (hAs : Std A) (hS : A ≠ SRO) {r L : Nat}
    (hlen : r + L + 1 = A.length) (hL : 0 < L) (hp : par A 0 (r + L) = some r)
    (he1 : entry A 1 (r + L) = 0) {ρ : Valn} {rkA : Bool → Nat → Nat} (hC : Cons A ρ) (hRA : Rk A rkA)
    {k : Nat} {σ : Valn} {rk : Bool → Nat → Nat}
    (hCN : Cons (TRIO.gexp A r L 0 0 (k + 2)) σ) (hRN : Rk (TRIO.gexp A r L 0 0 (k + 2)) rk) :
    Good3 A ρ ∧ Good3 (TRIO.gexp A r L 0 0 (k + 2)) σ ∧
    (∀ i, i < r → (¬ DepX A (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX A (r + L) false i → σ.v i = ρ.v i)) ∧
    (∀ k' q, k' + 1 < k + 2 → 0 < q → q < L → σ.o (r + (k' * L + q)) = ρ.o (r + q)) ∧
    (∀ k', k' + 1 < k + 2 → σ.o (r + k' * L) = omid A r L ρ) := by
  have I := sInv_std hAs hS
  have hE : A ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hxe : A.length - 1 = r + L := by omega
  have he2 : entry A 2 (r + L) = 0 := I.r12 _ he1
  have hn : 1 ≤ k + 2 := by omega
  have hn2 : 2 ≤ k + 2 := by omega
  have ht : lastTy A = 0 := by
    unfold lastTy; rw [hxe, if_neg (by omega), if_neg (by omega)]
  have hsrow : TRIO.srow A (A.length - 1) = 0 := by rw [← WfCofH1.lastTy_eq]; exact ht
  have he0 : entry A 0 r < entry A 0 (r + L) :=
    anc0_interval (anc0_of_par A 0 r (r + L) hp) (r + L) (by omega) (le_refl _)
  have hzT : ¬ (TRIO.entry A 0 (A.length - 1) = 0 ∧ TRIO.entry A 1 (A.length - 1) = 0 ∧
      TRIO.entry A 2 (A.length - 1) = 0) := by
    intro h
    have h0 : entry A 0 (A.length - 1) = 0 := h.1
    rw [hxe] at h0; omega
  have hpar : par A (TRIO.srow A (A.length - 1)) (A.length - 1) = some r := by
    rw [hsrow, hxe]; exact hp
  have hexp : expand A (k + 2) = TRIO.gexp A r L 0 0 (k + 2) := by
    rw [expand_eq_gexp_t0 A (k + 2) (by omega) hzT hpar hsrow, show A.length - 1 - r = L by omega]
  have hGA := hG A ρ rkA hAs hS hE hC hRA
  have hNs : Std (TRIO.gexp A r L 0 0 (k + 2)) := by rw [← hexp]; exact Std.exp _ hAs
  have hlN : (TRIO.gexp A r L 0 0 (k + 2)).length = r + (k + 2) * L := lenN0 hlen hn
  have hnL : 2 * L ≤ (k + 2) * L := Nat.mul_le_mul_right L hn2
  have hNne : TRIO.gexp A r L 0 0 (k + 2) ≠ [] := by
    intro h; rw [h] at hlN; simp at hlN; omega
  have hGN : Good3 (TRIO.gexp A r L 0 0 (k + 2)) σ := hG _ σ rk hNs (ne_SRO_of_rk hRN) hNne hCN hRN
  have hcnt := hcnt_t1 hlen I.r0p I.z2 I.sibDec I.z1c I.uat
  have hRk1 : Rk (A.take (r + L)) rkA := rk_take (by omega) hRA hcnt
  have hC1 : Cons (A.take (r + L)) (drop1 A (r + L) rkA) := cons_of_rk hRk1
  have hoff := chg_off hlen hC hGA hC1 hRk1
  have hvD := t0_vals hlen hL hp hn I.r0p I.z2 I.sibDec I.z1c I.uat I.uab he2 hn2 (depLike_depX A (r + L))
    (read_not_dep hlen hL hp I.r0p I.z2 I.sibDec I.z1c I.uat I.uab) hC hGA hC1
    (fun i hi h => (hoff i hi).2 h) hCN hRN
  refine ⟨hGA, hGN, ?_, ?_, ?_⟩
  · intro i hi
    have h := hvD i (by rw [hlN]; omega)
    exact ⟨fun hd => by rw [h.1 (fun h' => hd h'.2), tau_o_lt hi],
      fun hd => by rw [h.2 (fun h' => hd h'.2), tau_v_lt hi]⟩
  · intro k' q hk' hq0 hq
    have hkL : k' * L + L ≤ (k + 2) * L := by
      have := Nat.mul_le_mul_right L (show k' + 1 ≤ k + 2 by omega); rw [Nat.succ_mul] at this; exact this
    rw [(hvD (r + (k' * L + q)) (by rw [hlN]; omega)).1 (fun h => by omega)]
    exact tau_o_mid hk' hq hq0
  · intro k' hk'
    have : k' * L + L ≤ (k + 2) * L := by
      have := Nat.mul_le_mul_right L (show k' + 1 ≤ k + 2 by omega); rw [Nat.succ_mul] at this; exact this
    rw [(hvD (r + k' * L) (by rw [hlN]; omega)).1 (fun h => by omega)]
    exact tau_o_root hk' hL

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HT0BaseB`** from the order residuals. -/
theorem hT0BaseB_of (hDV : HDropV3) (hF : HFrameV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HT0BaseB := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS r L hlen hL hp he1 ρ rkA hC hRA k σ rk hCN hRN g hg hjb
  have I := sInv_std hAs hS
  have hE : A ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨hGA, hGN, hoffD, hmidO, hσmid⟩ := t0_ctx hG hAs hS hlen hL hp he1 hC hRA hCN hRN
  have he2 : entry A 2 (r + L) = 0 := I.r12 _ he1
  have hgr : g < r := par_lt A 0 r g hg
  have hrg : r ∈ children A g := mem_children_iff.mpr ⟨by omega, hg⟩
  have h2 : entry A 2 g = 1 := I.bumpE2 g r hrg hjb
  have h1 : entry A 1 g ≠ 0 := by intro h; have := I.r12 g h; omega
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hsd := hSeeds A ρ0 rk0 C0 r L hlen hL hp he1 (k + 2) (by omega) σ hCN
  have hl := (hsd g hg).2.1 hjb h1 (by omega)
  have hUB : σ.v g < ρ.v g := by rw [← (hag0 g (by omega)).2]; exact hl.1
  exact t0_base_B hlen hL hp (by omega) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab I.r12 I.bumpE2 he1 he2
    (by omega) hC hGA hCN hGN rfl hoffD hmidO hg hjb hUB

open Ytosk.WfCofH2 Ytosk.WfCofH3 Ytosk.WfCofC1 Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2 in
/-- **`HT0BaseP`** from the order residuals. -/
theorem hT0BaseP_of (hDV : HDropV3) (hF : HFrameV3)
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hInv : ∀ M, Std M → M ≠ SRO → M ≠ [] → ∃ ρ rk, Inv3V3 M ρ rk) : HT0BaseP := by
  have hG : HGood3 := fun M ρ rk hM hS hne hC hR => by
    obtain ⟨σ, rkS, I⟩ := hInv M hM hS hne
    exact good3_congr I.good (agree_of_cons I.cons hC I.rank)
  intro A hAs hS r L hlen hL hp he1 ρ rkA hC hRA k σ rk hCN hRN g p hg hpg hjb
  have I := sInv_std hAs hS
  have hE : A ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨hGA, hGN, hoffD, hmidO, hσmid⟩ := t0_ctx hG hAs hS hlen hL hp he1 hC hRA hCN hRN
  have he2 : entry A 2 (r + L) = 0 := I.r12 _ he1
  have hgr : g < r := par_lt A 0 r g hg
  have hpgl : p < g := par_lt A 0 g p hpg
  have hgp : g ∈ children A p := mem_children_iff.mpr ⟨by omega, hpg⟩
  have h2 : entry A 2 p = 1 := I.bumpE2 p g hgp hjb
  have h1 : entry A 1 p ≠ 0 := by intro h; have := I.r12 p h; omega
  obtain ⟨ρ0, rk0, I0⟩ := hInv A hAs hS hE
  have C0 := ctx3 hDV hF hAs hS hE I0
  have hag0 := agree_of_cons I0.cons hC I0.rank
  have hsd := hSeeds A ρ0 rk0 C0 r L hlen hL hp he1 (k + 2) (by omega) σ hCN
  have hl := (hsd g hg).2.2 p hpg h1 (by omega) hjb
  have hUB : σ.v p < ρ.v p := by rw [← (hag0 p (by omega)).2]; exact hl.1
  exact t0_base_P hlen hL hp (by omega) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab I.r12 I.bumpE2 he1 he2
    (by omega) hC hGA hCN hGN rfl hoffD hσmid hg hpg hjb hUB

end Ytosk.LB

#print axioms Ytosk.LB.t0_base_B
#print axioms Ytosk.LB.t0_base_P
#print axioms Ytosk.LB.hT0BaseB_of
#print axioms Ytosk.LB.hT0BaseP_of

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

section
variable (hDI : HDropInputsV3) (hF : HFrameV3)
    (hAbsU : T0AtV3 (fun M ρ r L => T0AbsWU M r L ρ))
    (hSeeds : T0AtV3 (fun M ρ r L => ∀ n, 2 ≤ n → ∀ σ,
      Cons (TRIO.gexp M r L 0 0 n) σ → T0SeedsN M ρ r L n σ))
    (hQR : HQRInputsStepV3) (hQN : HQNInputsV3)
    (hBXU2 : T2AtV3 (fun M ρ => T2BelowAtV3U2 M ρ))
    (hSib3 : HSibColV3)
    (hVF21 : T2AtV3 (fun M ρ => SeedVFResV3R21 M ρ))
    (hK6 : T2AtV3 (fun M ρ => C2Kids6 M ρ))
    (hC2R4 : T2AtV3 (fun M ρ => ∀ r L q k,
      r + L + 1 = M.length → par M 2 (r + L) = some r → par M 0 (r + L) = some q → q ≠ r →
      (¬ ∃ Lc, CL M r = Lc ++ [q]) → upg M (r + L - 1) = some k → T2C2RootRel4 M ρ r L q))
    (hFD : T2AtV3 (fun M _ => T2CopyK FDshAt M))
    (hQNd : T2AtV3 (fun M ρ => ∀ r L q, r + L + 1 = M.length → par M 2 (r + L) = some r →
      par M 0 (r + L) = some q → q ≠ r → ∀ Lc, CL M r = Lc ++ [q] → T2VRAQNDom M ρ r L q Lc))
    (hSC : T2AtV3 (fun M _ => T2VRASeedC M))
    (hCopy : T2AtV3 (fun M _ => T2VRACopyEsc2 M))
    (hVD : T2AtV3 (fun M _ => T2VRAK (fun V V' a Lv _ u => VDomU V V' a Lv u) M))
    (hAGP : T2AtV3 (fun M _ => T2VRAK KAG2P M))

include hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP

/-- Surjectivity with one cofinality leaf: the `t = 0` count (`HCntAtG0`, `HCntStep0`) and the `t = 1` lower bound
(`HEngPath`) are proved; `HCntRoot2` (`t = 2`) remains. -/
theorem translation_surj_res39
    (hC : WfCofC3.HCntRoot2)
    {t : T} (hot : isOT t = true) {n : Nat} {tN : T}
    (hvN : Val (expand SRO n) tN) (hlt : t < tN) :
    ∃ B, Std B ∧ B ≠ SRO ∧ Val B t :=
  translation_surj_res38 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP
    (LB.hT0BaseB_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    (LB.hT0BaseP_of (hDropV3_of_inputs hDI) hF hSeeds
      (inv3V3_res30 hDI hF hAbsU hSeeds hQR hQN hBXU2 hSib3 hVF21 hK6 hC2R4 hFD hQNd hSC hCopy hVD hAGP))
    hC hot hvN hlt

end

#print axioms translation_surj_res39

end Ytosk.V3Main.SeedPF
