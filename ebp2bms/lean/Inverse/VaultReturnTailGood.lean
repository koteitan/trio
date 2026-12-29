import Inverse.VaultReturnLayerValuation

/-! # Well-formedness on the final copy even at the end of the whole matrix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure TailGood (M : Mat) (x : Nat) : Prop where
  ot_o : ∀ j, x < j → j < M.length → isOT ((valuation M).o j) = true
  ot_v : ∀ j, x ≤ j → j < M.length → isOT ((valuation M).v j) = true
  row : ∀ j, x < j → j < M.length → Row ((CL M j).map (valuation M).o)

theorem TailGood.out (hs : standard M) (g : TailGood M x) (lt : x < j) (jl : j < M.length) :
    (valuation M).o j = psi ((valuation M).v j)
      (spArg ((valuation M).v j) z (sumN ((CL M j).map (valuation M).o))) z := by
  have row := g.row j lt jl
  exact o_cl_loc (consistent hs.1 hs.2) jl (g.ot_v _ lt.le jl) (List.forall_mem_map.mp row.1) row.2

theorem BranchMap.tail {N : Mat} {V U : T} (hs : standard M) (hg : Good3 M (valuation M))
    (zero : entry M 2 i = 0) (tree : ∀ c, i ≤ c → c < M.length → Anc0 M i c)
    (vi : (valuation M).v i = V) (ui : (valuation N).v (i+d) = U)
    (ot : isOT U = true) (lt : V < U) (f : BranchMap M N i d V U) :
    TailGood N (i+d) := by
  have := f.size
  have cons := consistent hs.1 hs.2
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have val := t2GuardVal_of X J cons hg zero tree
  subst V U
  constructor
  · intro j hj jl
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ j)
    rw [Nat.add_comm d c]
    by_cases g : TRIO.le1 M i c
    · rw [(f.high _ (by omega) (by omega) g).1]
      exact isOT_sh (hg.ot_v _ (by omega)) ot lt (hg.ot_o _ (by omega))
    rw [(f.low _ (by omega) (by omega) g).1]
    exact hg.ot_o _ (by omega)
  · intro j hj jl
    rcases hj.eq_or_lt with rfl|hj
    · exact ot
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ j)
    rw [Nat.add_comm d c]
    by_cases g : TRIO.le1 M i c
    · rw [(f.high _ (by omega) (by omega) g).2]
      exact isOT_shf (hg.ot_v _ (by omega)) ot lt (hg.ot_v _ (by omega))
    rw [(f.low _ (by omega) (by omega) g).2]
    exact hg.ot_v _ (by omega)
  intro j hj jl
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ j)
  rw [Nat.add_comm d c]
  have ic : i < c := by omega
  have cl : c < M.length := by omega
  have row : Row ((CL M c).map (valuation M).o) := cl_vals cons hg cl
  rw [f.cl _ ic cl,List.map_map]
  by_cases gd : TRIO.le1 M i c
  · have shifted := shift_row (hg.ot_v i (ic.trans cl)) ot lt row
    rw [List.map_map] at shifted
    convert shifted using 1
    apply List.map_congr_left
    intro k mem
    have ch := cl_mem_children mem
    have ik := ic.trans (mem_children ch).1
    have kl := (mem_children ch).2
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 M i k
    · exact (f.high _ ik kl g).1
    rw [(f.low _ ik kl g).1]
    symm
    apply sh_fix (hg.ot_o _ kl)
    rw [o_cl_eq cons hg kl,lev_psi]
    exact val.1 c k ic.le cl ch (of_decide_eq_true (List.mem_filter.mp mem).2) gd g
  convert row using 1
  apply List.map_congr_left
  intro k mem
  have ch := cl_mem_children mem
  have ng : ¬ TRIO.le1 M i k := fun g =>
    gd (guard_par (tree _ ic.le cl) (mem_children_iff.mp ch).2 (mem_children ch).2 g)
  exact (f.low k (ic.trans (mem_children ch).1) (mem_children ch).2 ng).1



theorem TailGood.jump (hs : standard M) (g : TailGood M x)
    (zero : entry M 2 x = 0) (tree : ∀ c, x ≤ c → c < M.length → Anc0 M x c)
    (jl : j < M.length) (xk : x ≤ k) (e : upg M j = some k) :
    (valuation M).v j = (valuation M).v k := by
  have bot : entry M 2 j = 0 := by
    have := (sInvXJ_std hs.1 hs.2).1.z2 j
    have := (upg_e12 e).2
    omega
  have kl := upg_lt jl e
  have ne : x ≠ k := fun eq => upg_ne_e2z e (eq ▸ zero)
  obtain ⟨m,hp,hq,col',_⟩ := upg_spec e
  have sub := anc0_par (tree k xk kl) ne (par0_of_upgshape hq (e0_of_col col'))
  apply v_upg_eq (consistent hs.1 hs.2) jl (upg_e12 e).1 bot e
  · rw [hp];exact g.ot_v _ sub.le ((par_lt _ _ _ _ hp).trans jl)
  intro a h _ l hl
  exact g.ot_o _ ((xk.trans_lt (mem_children h).1).trans (mem_children hl).1) (mem_children hl).2

variable {V U : T}

theorem Layer.revalue_tail (hs : standard M) (f : Layer M x y u)
    (good : TailGood (M.take (y+u)) y)
    (zero : entry (M.take (y+u)) 2 y = 0)
    (tree : ∀ c, y ≤ c → c < (M.take (y+u)).length → Anc0 (M.take (y+u)) y c)
    (link : Structural.BranchMap (M.take (x+u)) (M.take (y+u)) x (y-x) V U) :
    Revalue (M.take (x+u)) x (offsetVal (valuation (M.take (y+u))) (y-x)) := by
  have st := Sibling.take (i:=y+u) hs
  have cons := consistent st.1 st.2
  have := f.before
  have := link.size
  have bound (j) (jl : j < (M.take (x+u)).length) : j+(y-x) < (M.take (y+u)).length := by omega
  constructor
  · exact fun j lt jl => good.ot_o _ (by omega : y < j+(y-x)) (bound j jl)
  · intro j lt jl
    have row := good.row _ (by omega : y < j+(y-x)) (bound j jl)
    rw [link.cl _ lt jl,List.map_map] at row
    exact row
  · intro j lt jl
    have out := good.out st (by omega : y < j+(y-x)) (bound j jl)
    rw [link.cl _ lt jl,List.map_map] at out
    exact out
  · intro j lt jl k xk jump
    have e := link.jump j lt jl k xk jump
    simp only [offsetVal]
    exact good.jump st zero tree (bound j jl) (by omega) e
  · intro j lt jl k xk hp bot none'
    have par := f.transfer_parent hs jl xk.le hp
    have := par1_entry_lt par
    have ot := good.ot_v _ (by omega : y ≤ k+(y-x)) ((par_lt _ _ _ _ par).trans (bound j jl))
    simp only [offsetVal]
    rw [(cons _ (bound j jl)).2,vRhs,if_neg (by omega),if_pos ((link.bot _ lt jl).trans bot),
      par,f.no_jump hs jl xk.le hp none']
    exact sf_ot (isOT_add ot isOT_one)
  intro j lt jl k xk hp top
  have par := f.transfer_parent hs jl xk.le hp
  have := par1_entry_lt par
  have ot := good.ot_v _ (by omega : y ≤ k+(y-x)) ((par_lt _ _ _ _ par).trans (bound j jl))
  have one : entry (M.take (x+u)) 2 j = 1 := by
    have := (sInvXJ_std (Sibling.take (i:=x+u) hs).1 (Sibling.take hs).2).1.z2 j
    omega
  have ne : entry (M.take (y+u)) 2 (j+(y-x)) ≠ 0 := by rw [link.bot _ lt jl];exact top
  have pieces : Pieces (blocks (M.take (y+u)) (valuation (M.take (y+u))) (j+(y-x))) :=
    pieces_iff.mpr (fun _ ch _ _ h =>
      ⟨good.ot_o _ (((show y < j+(y-x) by omega).trans (mem_children ch).1).trans (mem_children h).1)
        (mem_children h).2,o_psi_form cons (mem_children h).2⟩)
  have e := subscript cons (bound j jl) (by omega) ne par ot pieces
  rw [link.blocks_eq (Sibling.take hs) lt jl one] at e pieces
  rw [bump_weight pieces]
  exact e



#print axioms Layer.revalue_tail
#print axioms BranchMap.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
