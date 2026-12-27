import Inverse.VaultLocalSum

/-! # Strict upper bound for the grandparent subscript
The calculation of the two expressions follows Ytosk.V3LBT0B.t0_base_P.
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

theorem t0_strict_P {k : Nat} (hnk : n = k + 2)
    (hoffD : ∀ i, i < r → (¬ DepX M (r + L) true i → σ.o i = ρ.o i) ∧
      (¬ DepX M (r + L) false i → σ.v i = ρ.v i))
    (hσmid : ∀ k', k' + 1 < n → σ.o (r + k' * L) = omid M r L ρ)
    {g p : Nat} (hg : par M 0 r = some g) (hpg : par M 0 g = some p) (hjb : col M g = bump M p)
    (hLast : σ.o (r + (n - 1) * L) ≤ omid M r L ρ) :
    σ.v p < ρ.v p := by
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
  rw [eσ,eρ]
  apply add_lt_add_left
  apply omega_lt_omega (isOT_add hP0ot hTi'ot) (isOT_add hP0ot hTiot)
  apply add_lt_add_left
  apply omega_lt_omega (isOT_add hS1ot ho1S.1) (isOT_add hK0ot hXot)
  rw [hom] at hLast
  exact smaller_sum hKvot hOot _ hLast

#print axioms t0_strict_P
end
end Ytosk.LB

