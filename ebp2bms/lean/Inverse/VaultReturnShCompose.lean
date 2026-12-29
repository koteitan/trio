import Inverse.VaultReturnHeartRows

/-! # Composition of substitutions on ordinal terms -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U W : T}

theorem same_sh (hv : isOT V = true) {x : T} (hx : isOT x = true) : sh V V x = x := by
  induction x using (measure size).wf.induction with
  | h x ih =>
    cases x with
    | z => simp
    | psi s y c =>
      have tail := ih c (by change size c < size (psi s y c);simp only [size];omega) (isOT_rest hx)
      by_cases gt : V < s
      · have mid := ih y (by change size y < size (psi s y c);simp only [size];omega) (isOT_arg hx)
        have sub := ih (Ytosk.sub s V) (by
          change size (Ytosk.sub s V) < size (psi s y c)
          have := size_sub_le s V
          simp only [size];omega) (isOT_sub_sfx (isOT_sub hx) V)
        rw [sh_psi_gt gt,shf,sub,add_sub_cancel' hv (isOT_sub hx) gt.le,mid,tail]
      rw [sh_psi_le gt,tail]

theorem join_sh (hv : isOT V = true) (hu : isOT U = true) (le : V ≤ U)
    {x : T} (hx : isOT x = true) : sh U W (sh V U x) = sh V W x := by
  induction x using (measure size).wf.induction with
  | h x ih =>
    cases x with
    | z => simp
    | psi s y c =>
      have tail := ih c (by change size c < size (psi s y c);simp only [size];omega) (isOT_rest hx)
      by_cases gt : V < s
      · have mid := ih y (by change size y < size (psi s y c);simp only [size];omega) (isOT_arg hx)
        have sub := ih (Ytosk.sub s V) (by
          change size (Ytosk.sub s V) < size (psi s y c)
          have := size_sub_le s V
          simp only [size];omega) (isOT_sub_sfx (isOT_sub hx) V)
        have gt' := shf_lt_shf hv hu le hv (isOT_sub hx) le_rfl gt
        rw [shf_self] at gt'
        have eq : Ytosk.sub U U = z := by
          have he := shf_self (V:=U) (V':=z)
          simp only [shf,add_z_left,sh_eq_z_iff] at he
          exact he
        rw [sh_psi_gt gt,sh_psi_gt gt',sh_psi_gt gt,mid,tail]
        simp only [shf,sub_add_dist _ hu hu le_rfl,eq,add_z_left,sub]
      rw [sh_psi_le gt,sh_psi_le (show ¬ U < s from fun h => gt (le.trans_lt h)),sh_psi_le gt,tail]


#print axioms same_sh
#print axioms join_sh
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
