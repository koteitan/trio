import Inverse.VaultReturnGrowLast

/-! # Strict propagation through both powers of omega in a shifted index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

theorem shifted_weight (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (top : entry (M.take p) 2 i ≠ 0)
    (step : ∀ j ∈ children (M.take p) i, col (M.take p) j = bump (M.take p) i →
      ∀ k ∈ children (M.take p) j, ShiftGrows M p V U k)
    (ch : j ∈ children (M.take p) i) (eq : col (M.take p) j = bump (M.take p) i)
    (child : k ∈ children (M.take p) j)
    (inc : sh V U ((valuation (M.take p)).o k) < (valuation M).o k) :
    sh V U (bumpW (M.take p) (valuation (M.take p)) i) < bumpW M (valuation M) i := by
  have good := (hv _ hl).1.1
  have kl := (mem_children child).2
  have less := (le_sh v u lt.le (good.ot_o _ kl)).trans_lt inc
  rw [List.length_take] at kl
  have := (mem_children ch).1
  have := (mem_children child).1
  obtain ⟨A,row⟩ := grew_last hs hv hl.le top ch (anc0_of_child child) (by omega) less
  obtain ⟨B,sub⟩ := grew_last hs hv hl.le (by rw [show entry (M.take p) 2 j = 1 from e2_of_col eq];decide)
    child (.refl _) (by omega) less
  have bump : sh V U (bumpTerm (M.take p) (valuation (M.take p)) i j) <
      bumpTerm M (valuation M) i j := by
    have shape := eq
    rw [col_take M (by omega),bump_take M (by omega)] at shape
    have old := fun k (h : k ∈ children (M.take p) j) => good.ot_o k (mem_children h).2
    have new := fun k (h : k ∈ children M j) => hg.ot_o k (mem_children h).2
    have terms : ∀ t ∈ (children (M.take p) j).map (valuation (M.take p)).o, isOT t = true :=
      List.forall_mem_map.mpr old
    have up : ∀ k ∈ children (M.take p) j, isOT ((sh V U ∘ (valuation (M.take p)).o) k) = true :=
      fun k h => isOT_sh v u lt (old k h)
    unfold bumpTerm
    rw [if_pos eq,if_pos shape,sh_omega v u lt (isOT_sumN _ terms),sh_sumN v u lt terms,List.map_map]
    exact omega_lt_omega (isOT_sumN _ (List.forall_mem_map.mpr up))
      (isOT_sumN _ (List.forall_mem_map.mpr new))
      (StrictTake.kids_step up new (B:=[]) (by simp) sub
        (fun k h => (step j ch eq k h).le hs hv hg hl (mem_children h).2) inc [] (by simp))
  have old : ∀ t ∈ one :: (children (M.take p) i).map (bumpTerm (M.take p) (valuation (M.take p)) i),
      isOT t = true := List.forall_mem_cons.mpr
    ⟨isOT_one,List.forall_mem_map.mpr (fun _ _ => isOT_bumpTerm good _ _)⟩
  have up : ∀ j ∈ children (M.take p) i,
      isOT ((sh V U ∘ bumpTerm (M.take p) (valuation (M.take p)) i) j) = true :=
    fun _ _ => isOT_sh v u lt (isOT_bumpTerm good _ _)
  have new := fun j (_ : j ∈ children M i) => isOT_bumpTerm hg i j
  unfold bumpW
  rw [sh_omega v u lt (isOT_sumN _ old),sh_sumN v u lt old,List.map_cons,sh_one,List.map_map]
  apply omega_lt_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr up⟩))
    (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr new⟩))
  exact StrictTake.kids_step up new (B:=[]) (by simp) row
    (fun j hj => shift_bump_le hs hv hg hl v u lt hj (step j hj)) bump [one] (by simp [isOT_one])



theorem index_bump (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (hi : i < (M.take p).length) (pos : entry (M.take p) 1 i ≠ 0) (top : entry (M.take p) 2 i ≠ 0)
    (hp : par (M.take p) 1 i = some m) (gt : V < (valuation (M.take p)).v m)
    (fix : shf V U ((valuation (M.take p)).v m) = (valuation (M.take p)).v m)
    (step : ∀ j ∈ children (M.take p) i, col (M.take p) j = bump (M.take p) i →
      ∀ k ∈ children (M.take p) j, ShiftGrows M p V U k) :
    shf V U ((valuation (M.take p)).v i) = (valuation (M.take p)).v i ∨
    shf V U ((valuation (M.take p)).v i) < (valuation M).v i := by
  have st := Sibling.take (i:=p) hs
  have cons := consistent st.1 st.2
  have new := consistent hs.1 hs.2
  have good := (hv _ hl).1.1
  have ot := good.ot_v _ ((par_lt _ _ _ _ hp).trans hi)
  have old : Pieces (blocks (M.take p) (valuation (M.take p)) i) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons good (mem_children h).2)
  have full : Pieces (blocks M (valuation M) i) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o new hg (mem_children h).2)
  rw [subscript cons hi pos top hp ot old,shf_add v u lt ot old.ot gt.le,fix]
  by_cases all : ∀ j ∈ children (M.take p) i, col (M.take p) j = bump (M.take p) i →
      ∀ k ∈ children (M.take p) j, sh V U ((valuation (M.take p)).o k) = (valuation (M.take p)).o k
  · left
    exact congrArg _ (fixed_blocks v u lt old (by
      simp only [blocks,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp];exact all))
  push Not at all
  obtain ⟨j,hj,e,k,hk,ne⟩ := all
  have less := shifted_weight hs hv hg hl v u lt top step hj e hk ((step j hj e k hk).resolve_left ne)
  rw [bump_weight old,bump_weight full] at less
  have mp := par_lt _ _ _ _ hp
  rw [List.length_take] at hi
  have root := read_prefix hs hv (by omega : i < p) mp hl.le (.inl hp)
  rw [par_take M 1 _ (by omega)] at hp
  rw [entry_take M 1 (by omega)] at pos
  rw [entry_take M 2 (by omega)] at top
  right
  rw [subscript new (by omega : i < M.length) pos top hp (by rwa [← root]) full,← root]
  exact add_lt_add_left _ less

#print axioms index_bump
#print axioms shifted_weight
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
