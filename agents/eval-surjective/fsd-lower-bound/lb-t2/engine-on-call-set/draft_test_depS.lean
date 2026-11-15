/-
Typing check (not part of the build): `lb_engine_depS` composes with the output of `qr_shapes`, `sv_shapes` and
`qn_shapes` (V3T2Top). The remaining hypotheses are left as hypotheses.
-/
import Ytosk.V3ALbEDepS

namespace Ytosk.ALbE
open T Ytosk Ytosk.LB

section
variable {M : Mat} {ρ σ : Valn} {rkM : Bool → Nat → Nat} {η : T} {r L : Nat}

/-- qr (class cnt): `S = SE = {o(r)}`, no weak call. -/
example (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM) (hbM : r + L ≤ M.length)
    (hsh : (∀ c, c < r + L → DepS M (SR r) false c → CL M c = []) ∧ OSh M (SR r) (r + L) ∧
      VSh M (SR r) (r + L))
    (hOffO : ∀ i, i < r + L → ¬ DepS M (SR r) true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < r + L → ¬ DepS M (SR r) false i → σ.v i = ρ.v i)
    (hBase : RO η (ρ.o r) (σ.o r))
    (hEo : ∀ i, i < r + L → DepS M (SR r) true i → ¬ SR r true i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, i < r + L → DepS M (SR r) false i → ¬ SR r false i → σ.v i = vRhs M σ i)
    (hScO : ∀ i c, i < r + L → c ∈ children M i → DepS M (SR r) true c → c < r + L)
    (hScU : ∀ i k, i < r + L → upg M i = some k → DepS M (SR r) false k → k < r + L)
    (hScB : ∀ i j k, i < r + L → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepS M (SR r) true k → k < r + L)
    (hSo : ∀ i, i < r + L → DepS M (SR r) true i → Single (σ.o i))
    (hSv : ∀ i, i < r + L → DepS M (SR r) false i → isOT (σ.v i) = true)
    (hArg : ∀ s, ρ.o r ≠ psi s z z) :
    ∀ i, i < r + L → DepS M (SR r) true i → fsD (ρ.o i) η ≤ σ.o i := by
  intro i hi hd
  exact lb_depS_fsD (S := SR r) (SE := SR r) (W := fun _ _ => False) hC hG hRM hbM (fun _ _ h => DepS.seed h)
    hOffO hOffV (fun j hj => by obtain ⟨_, rfl⟩ := hj; exact hBase) (fun j hj => by cases hj.1)
    hEo hEv hsh.1 (oShW_of_oSh hsh.2.1) hsh.2.2 (fun _ _ _ h => ⟨h, fun h' => h'⟩) (fun _ _ _ h => h)
    hScO hScU hScB hSo hSv
    (fun i L c R _ _ _ _ _ hc => by
      obtain ⟨_, rfl⟩ := hc
      exact Or.inr (Or.inr (fun s hs => absurd hs (hArg s)))) hi hd

/-- sv (class upg): `S = {o(r), v(x − 1)}`, chain `SE = {o(r)}`. -/
example (hC : Cons M ρ) (hG : Good3 M ρ) (hRM : Rk M rkM) (hbM : r + L ≤ M.length)
    (hDvNil : ∀ c, c < r + L → DepS M (SV r (r + L - 1)) false c → CL M c = [])
    (hOSh : OSh M (SV r (r + L - 1)) (r + L)) (hVSh : VSh M (SV r (r + L - 1)) (r + L))
    (hOffO : ∀ i, i < r + L → ¬ DepS M (SV r (r + L - 1)) true i → σ.o i = ρ.o i)
    (hOffV : ∀ i, i < r + L → ¬ DepS M (SV r (r + L - 1)) false i → σ.v i = ρ.v i)
    (hBase : RO η (ρ.o r) (σ.o r))
    (hEo : ∀ i, i < r + L → DepS M (SR r) true i → ¬ SR r true i → σ.o i = oRhs M σ i)
    (hEv : ∀ i, i < r + L → DepS M (SR r) false i → ¬ SR r false i → σ.v i = vRhs M σ i)
    (hnV : ¬ DepS M (SR r) false (r + L - 1))
    (hScO : ∀ i c, i < r + L → c ∈ children M i → DepS M (SR r) true c → c < r + L)
    (hScU : ∀ i k, i < r + L → upg M i = some k → DepS M (SR r) false k → k < r + L)
    (hScB : ∀ i j k, i < r + L → j ∈ children M i → col M j = bump M i → k ∈ children M j →
      DepS M (SR r) true k → k < r + L)
    (hSo : ∀ i, i < r + L → DepS M (SR r) true i → Single (σ.o i))
    (hSv : ∀ i, i < r + L → DepS M (SR r) false i → isOT (σ.v i) = true)
    (hArg : ∀ s, ρ.o r ≠ psi s z z) :
    ∀ i, i < r + L → DepS M (SR r) true i → fsD (ρ.o i) η ≤ σ.o i := by
  intro i hi hd
  exact lb_depS_fsD (S := SV r (r + L - 1)) (SE := SR r) (W := fun _ _ => False) hC hG hRM hbM
    (fun _ _ h => DepS.seed (Or.inl h))
    hOffO hOffV (fun j hj => by obtain ⟨_, rfl⟩ := hj; exact hBase) (fun j hj => by cases hj.1)
    hEo hEv hDvNil (oShW_of_oSh hOSh) hVSh
    (fun j _ _ h => ⟨(fun hs => by
      rcases hs with hs | hs
      · exact h hs
      · exact Bool.noConfusion hs.1), fun h' => h'⟩)
    (fun j _ hdj _ hs => by
      rcases hs with hs | hs
      · cases hs.1
      · obtain ⟨_, rfl⟩ := hs; exact hnV hdj)
    hScO hScU hScB hSo hSv
    (fun i L c R _ _ _ _ _ hc => by
      obtain ⟨_, rfl⟩ := hc
      exact Or.inr (Or.inr (fun s hs => absurd hs (hArg s)))) hi hd

end

end Ytosk.ALbE
