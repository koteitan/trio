import Inverse.VaultLocalSum

/-! # Strict upper bound for the parent subscript
The calculation of the two expressions follows Ytosk.V3LBT0B.t0_base_B.
-/
namespace Ytosk.LB
open T Ytosk Ytosk.WfQrL1
open Ytosk.Inverse.Horizontal.Local (smaller_sum smaller_power)

section
variable {M : Mat} {r L n : Nat} (hlen : r + L + 1 = M.length) (hL : 0 < L)
  (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n)
  (hR0 : R0P M) (hZ2 : Z2 M) (hSD : SibDec M) (hZ1 : Z1C M) (hUAT : UAT M) (hUAB : UAB M)
  (hR12 : R12 M) (hBE : BumpE2 M)
  (he1 : entry M 1 (r + L) = 0) (he2 : entry M 2 (r + L) = 0) (hn2 : 2 ≤ n)
  {ρ σ : Valn} (hC : Cons M ρ) (hG : Good3 M ρ)
  (hCN : Cons (TRIO.gexp M r L 0 0 n) σ) (hGN : Good3 (TRIO.gexp M r L 0 0 n) σ)
include hlen hL hp hn hR0 hZ2 hSD hZ1 hUAT hUAB hR12 hBE he1 he2 hn2 hC hG hCN hGN

theorem t0_strict_B {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hmidO : ∀ k' q, k' + 1 < n → 0 < q → q < L → σ.o (r + (k' * L + q)) = ρ.o (r + q))
    {g : Nat} (hg : par M 0 r = some g) (hjb : col M r = bump M g)
    (hLast : bumpTerm (TRIO.gexp M r L 0 0 n) σ g (r + (n-1)*L) ≤
      omega (sumN ((children (M.take (r+L)) r).map ρ.o))) :
    σ.v g < ρ.v g := by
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
  rw [eσ,eρ]
  apply add_lt_add_left
  apply omega_lt_omega (isOT_add hS1ot hO'S.1) (isOT_add hP0ot hXot)
  exact smaller_power hLbot hG0ot _ hLast

#print axioms t0_strict_B
end
end Ytosk.LB

