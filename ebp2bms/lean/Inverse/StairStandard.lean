import Inverse.AfterLimit

/-! # Which single columns can be appended to a staircase -/
namespace Ytosk.Inverse.Levels
open T Forest Sibling
open Principal (standard)
variable {M P : Mat} {d i n : Nat}

theorem lower_index (hd : 0 < d) (hs : standard (M ++ [(d,i+1,0)])) :
    standard (M ++ [(d,i,0)]) := by
  let N := M ++ [(d,i+1,0)]
  have h : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N M.length = (d,i+1,0) := Blocks.col_right _ [(d,i+1,0)] 0
  obtain ⟨q,hq⟩ := par1_exists h.e00 h.r01 (by rw [e1_of_col hc]; omega : 0 < entry N 1 M.length)
  have hv := pred_level h hq
  rw [e1_of_col hc] at hv
  have he := anc0_e0_lt (anc0_of_par N 1 q M.length hq) (par_lt _ _ _ _ hq).ne
  rw [e0_of_col hc] at he
  have hh : Copy N M q (d-entry N 0 q) 0 := copy (row _ _) hq hd rfl rfl
  have hz : entry N 2 q = 0 := by
    by_cases hem : entry N 2 q = 0
    · exact hem
    have := h.z2 q
    obtain ⟨j,hj,hji⟩ := anc0_child (anc0_of_par _ _ _ _ hq) (par_lt _ _ _ _ hq).ne
    have hl := par1_between hq _ hji (par_lt _ _ _ _ hj)
    rw [e1_of_col hc] at hl
    have hn := h.loc.2.1 q j (by omega)
      (mem_children_iff.mpr ⟨hji.le.trans_lt (by simp [N]),hj⟩)
    omega
  have hl : col N q = (entry N 0 q,i,0) := by
    rw [col_eq_entries,hz,show entry N 1 q = i by omega]
  have ht := (hh.first hs hl).2
  simpa [Nat.add_sub_of_le he.le] using ht

theorem lower_index_all (hd : 0 < d) (hs : standard (M ++ [(d,n,0)])) (hi : i ≤ n) :
    standard (M ++ [(d,i,0)]) := by
  induction n with
  | zero => rwa [show i = 0 by omega]
  | succ n ih =>
    rcases hi.eq_or_lt with rfl|hx
    · exact hs
    exact ih (lower_index hd hs) (by omega)

theorem stair_col (P : Mat) (h : i < n) :
    col (P ++ stairs n) (P.length+i) = (i+1,i+1,0) := by
  rw [Blocks.col_right]; simp [col,List.getD_eq_getElem?_getD,stairs,h,Nat.add_comm]

theorem lower_depth (h : i < n) (hs : standard (P ++ stairs n ++ [(i+2,0,0)])) :
    standard (P ++ stairs n ++ [(i+1,i+1,0)]) := by
  let M := P ++ stairs n
  let N := M ++ [(i+2,0,0)]
  have hl : M.length = P.length + n := by simp [M,stairs]
  have hc : col N M.length = (i+2,0,0) := Blocks.col_right _ [(i+2,0,0)] 0
  have hh (j : Nat) (hj : j < n) : col N (P.length+j) = (j+1,j+1,0) := by
    rw [← col_take _ (by omega : P.length+j < M.length),show N.take M.length = M from List.take_left]
    exact stair_col P hj
  have hp : par N 0 M.length = some (P.length+i) := by
    rw [par0_spec,e0_of_col hc,e0_of_col (hh i h)]
    refine ⟨by omega,by omega,?_⟩
    intro j hj hj'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : P.length ≤ j)
    rw [e0_of_col (hh j (by omega))]; omega
  have he : Copy N M (P.length+i) 0 0 := copy (row _ _) hp (by simp) rfl rfl
  exact (he.first hs (hh i h)).2

theorem stair_standard (h : Gaps.High P) (hd : 0 < d) (hd' : d ≤ n+1) (hi : i ≤ d) :
    standard (P ++ stairs n ++ [(d,i,0)]) := by
  apply lower_index_all hd _ hi
  generalize he : n+1-d = k
  induction k generalizing d i with
  | zero =>
    rw [show d = n+1 by omega,List.append_assoc,← stairs_succ]
    exact stairs_std h _
  | succ k ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact lower_depth (by omega) (lower_index_all (by omega) (ih (i := 0) (by omega)
      (by omega) (by omega) (by omega)) (by omega))

#print axioms stair_standard
end Ytosk.Inverse.Levels

namespace Ytosk.Inverse.After
open T Forest Levels
variable {P : Mat}

theorem standard (h : Gaps.High P) : Principal.standard (limit P) := by
  have he : Levels.limit P = P ++ stairs 3 := by
    rw [Levels.limit,Woods.limit,Graft.diag,List.append_assoc,List.append_assoc]; rfl
  rw [limit,he]
  exact stair_standard h (by decide) (by decide) (by decide)

theorem upper_ot (h : Gaps.High P) : isOT (ceiling (Snoc.arg P)) = true := by
  let b := Snoc.arg P
  let t := term (Om one)
  have ho := h.base.seed.tree.data.2.2.ot
  have hl : t < b := (show t < Lift.W by decide).trans_le h.large
  have ht : isOT (app b (Low.part t)) = true := isOT_app_of h.base.seed.argOT
    (by decide : isOT (Low.part t) = true) (h.big _)
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h'|h'
  · exact (comps_lt ho g h').trans_le (le_app_self _ _)
  have hh : g = t ∨ g = z := by
    change g ∈ [t,z,z,z,z,z,z,z] at h'; simpa using h'
  apply lt_of_lt_of_le _ (le_app_self _ _)
  rcases hh with rfl|rfl
  · exact hl
  exact (z_le _).trans_lt hl

theorem range (h : Gaps.High P) : Low.Range P (limit P) :=
  (full ⟨h.base.seed,rfl⟩ (standard h) (upper_ot h)).range

#print axioms range
end Ytosk.Inverse.After
