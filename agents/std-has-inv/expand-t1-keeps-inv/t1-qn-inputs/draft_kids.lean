import Ytosk.V3AT1QnWit

namespace Ytosk.AT1
open T Ytosk Ytosk.WfQnE2 Ytosk.WfQnE3 Ytosk.WfBad Ytosk.V3Main Ytosk.WfExQ1 Ytosk.WfExQ2

/-- The last summand of a nonzero term is a single term. -/
theorem last_single : ∀ {t : T}, t ≠ z → ∃ s y, last t = psi s y z
  | z, h => absurd rfl h
  | psi a b z, _ => ⟨a, b, rfl⟩
  | psi _ _ (psi c d e), _ => last_single (t := psi c d e) (by simp)

/-- A standard term of cofinality `Ω_{μ+1}` has every summand at or above `Ω_{μ+1}`. -/
theorem allGe_of_cof_big {b μ : T} (hot : isOT b = true) (hc : cof b = .big μ) :
    AllGeT (psi (succ μ) z z) b := by
  have hbz : b ≠ z := by intro h; rw [h] at hc; simp [cof] at hc
  have hl : cof (last b) = .big μ := by rw [cof_last_g]; exact hc
  have hlot : isOT (last b) = true := isOT_last hot
  have hle := om_le_head_of_cof hlot hl
  obtain ⟨s, y, hs⟩ := last_single hbz
  rw [hs] at hle
  have hle' : psi (succ μ) z z ≤ psi s y z := hle
  intro q hq
  rw [← init_app_last b, summands_app] at hq
  rcases List.mem_append.mp hq with h | h
  · have hot' : isOT (app (init b) (psi s y z)) = true := by rw [← hs, init_app_last]; exact hot
    have := WfQrL3.last_le_summands hot' q h
    exact not_lt.mpr (le_trans hle' this)
  · rw [hs] at h
    simp [summands] at h
    rw [h]
    exact not_lt.mpr hle'

/-- `x + t ≠ 0` for a single term `t`. -/
theorem add_single_ne_z (c s y : T) : add c (psi s y z) ≠ z := by
  cases c with
  | z => simp [add]
  | psi a b c' =>
    simp only [add]
    split <;> simp

/-- If `x + t` is a single term `A` and `t` is a single term, then `t = A`. -/
theorem add_eq_single {X0 t A : T} (ht : ∃ s y, t = psi s y z) (hA : ∃ a b, A = psi a b z)
    (he : add X0 t = A) : t = A := by
  obtain ⟨s, y, rfl⟩ := ht
  obtain ⟨a, b, rfl⟩ := hA
  cases X0 with
  | z => simpa [add] using he
  | psi a' b' c' =>
    simp only [add] at he
    split at he
    · exact he
    · exact absurd (T.psi.inj he).2.2 (add_single_ne_z c' s y)

/-- The bump terms are standard. -/
theorem bumpTerm_ot {M : Mat} {ρ : Valn} (hG : Good3 M ρ) (i j : Nat) :
    isOT (bumpTerm M ρ i j) = true := by
  unfold bumpTerm
  split
  · apply isOT_omega
    exact isOT_sumN _ (fun t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
      exact hG.ot_o k (mem_children hk).2)
  · rfl

/-- **The bump grandchild of a candidate has the value of `r`**: if the bump term of `i` is `o(r)`, the last child
`j` of `i` is its bump child and `k` is the last child of `j`, then `o(k) = o(r)`.  `o(r) = ψ_μ(b_r)` is a fixed
point of `ω^·` (`seed_fix`, `cof b_r = Ω_{μ+1}`), `ω^·` is strictly increasing on standard terms, and a sum that
is a single term is its last summand. -/
theorem cand_kid_o {M : Mat} {ρ : Valn} {rk : Bool → Nat → Nat} (C : StepCtx3 M ρ rk) {r L : Nat}
    (hlen : r + L + 1 = M.length) (h1 : par M 1 (r + L) = some r) (hx2 : entry M 2 (r + L) = 0)
    (hqr : par M 0 (r + L) ≠ some r) {br : T} (hro : ρ.o r = psi (ρ.v r) br z) {i j k : Nat}
    {Li K : List Nat} (hch : children M i = Li ++ [j]) (hjb : col M j = bump M i)
    (hchj : children M j = K ++ [k]) (hW : bumpW M ρ i = ρ.o r) : ρ.o k = ρ.o r := by
  have I := C.I
  obtain ⟨hHD, _, _, _, hbr⟩ := qn_setup C hlen h1 hx2 hqr hro
  have hrot := hHD.rot
  have hfix : omega (psi (ρ.v r) br z) = psi (ρ.v r) br z :=
    (seed_fix hrot hbr (allGe_of_cof_big (isOT_arg hrot) hHD.cb)).2
  have hinj : ∀ X, isOT X = true → omega X = psi (ρ.v r) br z → X = psi (ρ.v r) br z := by
    intro X hX he
    rcases lt_trichotomy X (psi (ρ.v r) br z) with h | h | h
    · have := omega_lt_omega hX hrot h
      rw [he, hfix] at this
      exact absurd this (lt_irrefl' _)
    · exact h
    · have := omega_lt_omega hrot hX h
      rw [he, hfix] at this
      exact absurd this (lt_irrefl' _)
  have hjM : j < M.length := (mem_children (show j ∈ children M i by rw [hch]; simp)).2
  have hkM : k < M.length := (mem_children (show k ∈ children M j by rw [hchj]; simp)).2
  -- the exponent of the bump term of `i`
  have hl1 : ∀ u ∈ one :: Li.map (bumpTerm M ρ i), isOT u = true := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hu
      exact bumpTerm_ot I.good i d
  have hX : sumN (one :: (children M i).map (bumpTerm M ρ i)) =
      add (sumN (one :: Li.map (bumpTerm M ρ i))) (bumpTerm M ρ i j) := by
    rw [hch, List.map_append, List.map_singleton, ← List.cons_append]
    exact sumN_snoc_add hl1 (bumpTerm_ot I.good i j)
  have hXot : isOT (sumN (one :: (children M i).map (bumpTerm M ρ i))) = true := by
    apply isOT_sumN
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact isOT_one
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hu
      exact bumpTerm_ot I.good i d
  have hW' : omega (sumN (one :: (children M i).map (bumpTerm M ρ i))) = psi (ρ.v r) br z := by
    rw [← hro, ← hW]; rfl
  have h1' := hinj _ hXot hW'
  rw [hX] at h1'
  have hbt : bumpTerm M ρ i j = omega (sumN ((children M j).map ρ.o)) := by
    unfold bumpTerm; rw [if_pos hjb]
  have h2 := add_eq_single (by rw [hbt]; exact omega_psi_form _) ⟨_, _, rfl⟩ h1'
  rw [hbt] at h2
  -- the exponent of the bump term at `j`
  have hYot : isOT (sumN ((children M j).map ρ.o)) = true :=
    isOT_sumN _ (fun t ht => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      exact I.good.ot_o d (mem_children hd).2)
  have h3 := hinj _ hYot h2
  have hY : sumN ((children M j).map ρ.o) = add (sumN (K.map ρ.o)) (ρ.o k) := by
    rw [hchj, List.map_append, List.map_singleton]
    exact sumN_snoc_add (fun u hu => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
      exact I.good.ot_o d (mem_children (show d ∈ children M j by rw [hchj]; simp [hd])).2)
      (I.good.ot_o k hkM)
  rw [hY] at h3
  rw [hro]
  exact add_eq_single (o_psi_form I.cons hkM) ⟨_, _, rfl⟩ h3

#print axioms allGe_of_cof_big
#print axioms cand_kid_o

end Ytosk.AT1
