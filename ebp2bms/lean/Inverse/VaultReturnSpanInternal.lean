import Inverse.VaultReturnSpanParent

/-! # Resolve an upgrade whose target is internal to the shifted copy -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

theorem HeartMatch.internal_target (hs : standard M) (hv : Prior M)
    (f : HeartMatch M x a r u) (before : x < a) (size : a+u < M.length)
    (map : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U)
    (hj : j+1 = u) (path : Anc0 M a (a+j)) (bot : entry M 2 a = 0)
    (low : ¬ TRIO.le1 M a (a+j)) (ab : a ≤ b)
    (cand : Candidate M (a+j) b (entry M 0 (x+u) + (entry M 0 a - entry M 0 x))) :
    (valuation (M.take (x+u+1))).v (x+j) = (valuation M).v b ∧
      topped (M.take (a+u)) b ≠ true := by
  obtain ⟨mid,zero,⟨c,hp,hq,col'⟩,ha,hb,hd⟩ := cand
  have X := (sInvXJ_std hs.1 hs.2).1
  have nz : entry M 2 b = 1 := by have := X.z2 b;have := e2_of_col col';omega
  have lt := ab.lt_of_ne (by intro e;subst b;omega)
  have ac := anc0_par (earlier_path ha path ab) lt.ne (par0_of_upgshape hq (e0_of_col col'))
  have acl := ac.le
  have cb := par_lt _ _ _ _ hq
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le acl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ab
  have xl : x+u ≤ M.length := by omega
  obtain ⟨left,ng⟩ := f.pull_low_parent hs (by omega) xl size.le low hp
  have nk : ¬ TRIO.le1 M a (a+k) := by
    intro g
    obtain ⟨q,hq',gd⟩ := le1_par1_down g lt.ne'
    rw [hq] at hq'
    cases hq'
    exact ng gd
  have left' := (f.pull_low_parent hs (by omega) xl size.le nk hq).1
  have eq := f.low_middle (by omega) xl size.le low
  have eq' := f.low_middle (by omega) xl size.le nk
  have ej : entry M 2 (a+j) = entry M 2 (x+j) := e2_of_col (f _ (by omega))
  have ek : entry M 2 (a+k) = entry M 2 (x+k) := e2_of_col (f _ (by omega))
  have em : entry M 2 (a+m) = entry M 2 (x+m) := e2_of_col (f _ (by omega))
  have dep := f.depth (by omega : k < u)
  have dep' := f.depth (by omega : m < u)
  have can : Candidate M (x+j) (x+k) (entry M 0 (x+j+1)) := by
    refine ⟨by omega,by omega,⟨_,left,left',?_⟩,
      (f.ancestor (by omega) (by omega : k ≤ j) (f.depth (by omega))).mpr ha,by omega,?_⟩
    · rw [col_eq_entries] at col' ⊢
      simp only [Prod.mk.injEq] at col' ⊢
      omega
    rw [Nat.add_assoc,hj]
    omega
  obtain ⟨value,op⟩ := can.realize hs hv (by omega)
  rw [Nat.add_assoc x j 1,hj] at value op
  have op' := branch_open hs map (by omega) xl (by omega : 0 < k) (by omega) (ek.symm.trans nz) op
  have ng' : ¬ TRIO.le1 (M.take (x+u)) x (x+k) := by
    rw [take_guard xl (by omega)]
    exact mt (f.guarded (by omega) (by omega) (by omega)).mp nk
  have e := (map.low _ (by omega) (by rw [List.length_take];omega) ng').2
  rw [show x+k+(a-x) = a+k by omega,frozen hs hv (by omega) xl op,
    frozen hs hv (by omega) size.le op'] at e
  exact ⟨value.trans e.symm,op'⟩


#print axioms HeartMatch.internal_target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
