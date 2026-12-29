import Inverse.VaultReturnBranchOutput

/-! # Comparison through all bump grandchildren using the target call ranks -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {N : Mat}
namespace BranchBound
variable (f : BranchBound N M x i c d)
include f

theorem sum_le {F G : Nat → T} (path : Anc0 N i j)
    (l : ∀ k ∈ children N j, isOT (F k) = true)
    (r : ∀ k ∈ children M (j+d), isOT (G k) = true)
    (le : ∀ k ∈ children N j, F k ≤ G (k+d)) (P : List T) (good : ∀ e ∈ P, isOT e = true) :
    sumN (P ++ (children N j).map F) ≤ sumN (P ++ (children M (j+d)).map G) := by
  obtain ⟨R,eq⟩ : ∃ R, children M (j+d) = (children N j).map (· + d) ++ R := by
    rw [← f.children_eq path,children_take]
    exact ⟨_,AT0.filter_lt_split _ _ (children_sorted M _)⟩
  rw [eq] at r ⊢
  rw [List.forall_mem_append,List.forall_mem_map] at r
  rw [List.map_append,List.map_map,← List.append_assoc]
  have go : ∀ t ∈ P ++ (children N j).map (G ∘ (· + d)), isOT t = true :=
    List.forall_mem_append.mpr ⟨good,List.forall_mem_map.mpr r.1⟩
  refine le_trans (sumN_le2 ?_ (List.forall_mem_append.mpr ⟨good,List.forall_mem_map.mpr l⟩) go)
    (le_sumN_append _ _ go (List.forall_mem_map.mpr r.2))
  clear good go
  induction P with
  | nil => exact forall2_map_le le
  | cons a P ih => exact .cons le_rfl ih

theorem weight_le (h : Ready M (valuation M) rk n)
    (path : Anc0 N i j) (hr : rk false (j+d) < rk true n)
    (pos : entry M 1 (j+d) ≠ 0) (top : entry M 2 (j+d) ≠ 0)
    (step : ∀ k, Anc0 N i k → TNB N k → rk true (k+d) < rk false (j+d) →
      (valuation N).o k ≤ (valuation M).o (k+d)) :
    bumpW N (valuation N) j ≤ bumpW M (valuation M) (j+d) := by
  have jl := (f.limits path).2.2.2
  have old := fun k (_ : k ∈ children N j) => isOT_bumpTerm f.good j k
  have new := h.bumps jl hr pos top
  apply omega_le_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr old⟩))
    (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr new⟩))
  apply f.sum_le path old new _ [one] (by simp [isOT_one])
  intro b hb
  unfold bumpTerm
  by_cases eq : col N b = bump N j
  · have sh := f.shape path hb eq
    have rank := ((h.rank _ jl).2.2 pos).2.2 top _ (f.child path hb) sh
    have left := fun k (hk : k ∈ children N b) => f.good.ot_o _ (mem_children hk).2
    have right := fun k (hk : k ∈ children M (b+d)) =>
      h.out _ (mem_children hk).2 ((rank k hk).trans hr)
    have inner := path.trans (anc0_of_child hb)
    rw [if_pos eq,if_pos sh]
    apply omega_le_omega (isOT_sumN _ (List.forall_mem_map.mpr left))
      (isOT_sumN _ (List.forall_mem_map.mpr right))
    apply f.sum_le inner left right _ [] (by simp)
    intro k hk
    apply step k (inner.trans (anc0_of_child hk)) _ (rank _ (f.child inner hk))
    intro m hp e
    rw [(mem_children_iff.mp hk).2] at hp
    cases hp
    have := grand_zero f.left hb eq hk
    have := e2_of_col e
    omega
  rw [if_neg eq]
  exact z_le _


theorem weight_sub (h : Ready M (valuation M) rk n)
    (path : Anc0 N i j) (hr : rk false (j+d) < rk true n)
    (pos : entry N 1 j ≠ 0) (top : entry N 2 j ≠ 0)
    (par : Ytosk.par N 1 j = some k) (par' : Ytosk.par M 1 (j+d) = some (k+d))
    (le : (valuation N).v k ≤ (valuation M).v (k+d))
    (step : ∀ k, Anc0 N i k → TNB N k → rk true (k+d) < rk false (j+d) →
      (valuation N).o k ≤ (valuation M).o (k+d)) :
    (valuation N).v j ≤ (valuation M).v (j+d) := by
  obtain ⟨a,b,l,jl⟩ := f.limits path
  have := f.room
  have len : j < N.length := by omega
  have pos' : entry M 1 (j+d) ≠ 0 := by have := par1_entry_lt par';omega
  have bot := f.link.bot _ a l
  rw [entry_take M 2 (by omega),entry_take N 2 (by omega)] at bot
  have top' := bot.symm ▸ top
  have small := f.good.ot_v _ ((par_lt _ _ _ _ par).trans len)
  have big := h.sub _ ((par_lt _ _ _ _ par').trans jl) ((((h.rank _ jl).2.2 pos').1 _ par').trans hr)
  have old := fun k (_ : k ∈ children N j) => isOT_bumpTerm f.good j k
  have new := h.bumps jl hr pos' top'
  have full := consistent f.left.1 f.left.2
  have ot : isOT (bumpW N (valuation N) j) = true :=
    isOT_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr old⟩))
  have ot' : isOT (bumpW M (valuation M) (j+d)) = true :=
    isOT_omega (isOT_sumN _ (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr new⟩))
  rw [(full _ len).2,(h.cons _ jl).2,vRhs,vRhs,if_neg pos,if_neg top,if_neg pos',if_neg top',par,par']
  change sf (add ((valuation N).v k) (bumpW N (valuation N) j)) ≤
    sf (add ((valuation M).v (k+d)) (bumpW M (valuation M) (j+d)))
  rw [sf_ot (isOT_add small ot),sf_ot (isOT_add big ot')]
  exact (add_le_add_right _ big ot le).trans (add_le_add_left _ (f.weight_le h path hr pos' top' step))

end BranchBound
#print axioms BranchBound.weight_sub


#print axioms BranchBound.weight_le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
