import Inverse.VaultReturnStructuralMap

/-! # Pull an actual evaluation back along a layer -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

theorem Layer.transfer_parent (hs : standard M) (f : Layer M x y u)
    (len : j < (M.take (x+u)).length) (xk : x ≤ k) (hp : par (M.take (x+u)) 1 j = some k) :
    par (M.take (y+u)) 1 (j+(y-x)) = some (k+(y-x)) := by
  have := f.before
  have := par_lt _ _ _ _ hp
  rw [List.length_take] at len
  rw [par_take M 1 _ (by omega)] at hp ⊢
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le xk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  rw [show x+r+(y-x) = y+r by omega,show x+s+(y-x) = y+s by omega]
  exact (f.parent_iff hs (by omega)).mp hp

theorem Layer.no_jump (hs : standard M) (f : Layer M x y u)
    (len : j < (M.take (x+u)).length) (xk : x ≤ k) (hp : par (M.take (x+u)) 1 j = some k)
    (none' : upg (M.take (x+u)) j = none) : upg (M.take (y+u)) (j+(y-x)) = none := by
  have := f.before
  have := par_lt _ _ _ _ hp
  rw [List.length_take] at len
  rw [par_take M 1 _ (by omega)] at hp
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le xk
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  rw [show x+r+(y-x) = y+r by omega]
  cases eq : upg (M.take (y+u)) (y+r) with
  | none => rfl
  | some a =>
    obtain ⟨_,e⟩ := f.pull_jump hs hp eq
    rw [none'] at e;contradiction

theorem Layer.revalue (hs : standard M) (hv : Prior M) (f : Layer M x y u)
    (hl : y+u < M.length)
    (link : Structural.BranchMap (M.take (x+u)) (M.take (y+u)) x (y-x) V U) :
    Revalue (M.take (x+u)) x (offsetVal (valuation (M.take (y+u))) (y-x)) := by
  have st := Sibling.take (i:=y+u) hs
  have cons := consistent st.1 st.2
  have good := (hv _ hl).1.1
  have := link.size
  have bound (j) (jl : j < (M.take (x+u)).length) : j+(y-x) < (M.take (y+u)).length := by omega
  constructor
  · exact fun j _ jl => good.ot_o _ (bound j jl)
  · intro j lt jl
    have row := cl_vals cons good (bound j jl)
    rw [link.cl _ lt jl,List.map_map] at row
    exact row
  · intro j lt jl
    have out := o_cl_eq cons good (bound j jl)
    rw [link.cl _ lt jl,List.map_map] at out
    exact out
  · intro j lt jl k xk jump
    have e := link.jump j lt jl k xk jump
    have bot : entry (M.take (y+u)) 2 (j+(y-x)) = 0 := by
      have := (sInvXJ_std st.1 st.2).1.z2 (j+(y-x))
      have := (upg_e12 e).2
      omega
    simp only [offsetVal]
    exact v_upg_eq cons (bound j jl) (upg_e12 e).1 bot e (vOpt_ot good (bound j jl))
      (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
  · intro j lt jl k xk hp bot none'
    have par := f.transfer_parent hs jl xk.le hp
    have := par1_entry_lt par
    have ot := good.ot_v _ ((par_lt _ _ _ _ par).trans (bound j jl))
    simp only [offsetVal]
    rw [(cons _ (bound j jl)).2,vRhs,if_neg (by omega),if_pos ((link.bot _ lt jl).trans bot),
      par,f.no_jump hs jl xk.le hp none']
    exact sf_ot (isOT_add ot isOT_one)
  intro j lt jl k xk hp top
  have par := f.transfer_parent hs jl xk.le hp
  have := par1_entry_lt par
  have ot := good.ot_v _ ((par_lt _ _ _ _ par).trans (bound j jl))
  have one : entry (M.take (x+u)) 2 j = 1 := by
    have := (sInvXJ_std (Sibling.take (i:=x+u) hs).1 (Sibling.take hs).2).1.z2 j
    omega
  have ne : entry (M.take (y+u)) 2 (j+(y-x)) ≠ 0 := by rw [link.bot _ lt jl];exact top
  have pieces : Pieces (blocks (M.take (y+u)) (valuation (M.take (y+u))) (j+(y-x))) :=
    pieces_iff.mpr (fun _ _ _ _ h => single_o cons good (mem_children h).2)
  have e := subscript cons (bound j jl) (by omega) ne par ot pieces
  rw [link.blocks_eq (Sibling.take hs) lt jl one] at e pieces
  rw [bump_weight pieces]
  exact e


#print axioms Layer.revalue
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
