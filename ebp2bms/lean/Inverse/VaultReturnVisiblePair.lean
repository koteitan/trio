import Inverse.VaultReturnFirstVisible

/-! # Aligned first arguments at a final rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure VisiblePair (M : Mat) (x a y u m : Nat) : Prop where
  left : FirstZero M x (x+m) (x+u)
  high : entry M 1 (a+m) = entry M 1 a + 1
  top : entry M 2 (a+m) = 1
  child : a+m ∈ children M a
  path : Anc0 M (a+m) (a+u)
  empty : CL (M.take (a+u)) (a+m) = []
  counted : a+m ∈ CL M a
  full : (valuation M).v (a+m) = (valuation (M.take y)).v (x+m)
  bound : (valuation M).v a < (valuation (M.take y)).v (x+m)
  order : (valuation (M.take y)).o (x+m) ≤ (valuation M).o (a+m)

theorem VisiblePair.drop (hs : standard M) (f : VisiblePair M x a y u m)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u) :
    a+u ∈ children M (a+m) ∧ entry M 2 (a+u) = 0 ∧
    entry M 1 (a+u) ≤ entry M 1 a ∧
    (entry M 1 (a+u) < entry M 1 (x+u) ∨ entry M 1 (x+u) = entry M 1 x + 1) := by
  have := fit.before
  have := fit.depth
  have := f.left.old
  have := gap.size
  obtain ⟨leaf,zero,le⟩ := f.left.leaf
  have path := f.path
  obtain ⟨b,hb,hp⟩ := child_toward path (by omega) gap.size
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp hb).2
  have := fit.same.depth (by omega : m < u)
  have hd := gap.drop
  rw [entry_col M (a+u)] at hd
  simp only [heartCol,TRIO.collt] at hd
  obtain rfl : b = a+u := by
    by_contra ne'
    have := anc0_e0_lt hp ne'
    omega
  have root := fit.same.middle fit.pos
  simp only [Nat.add_zero,if_pos (le1_self (by omega : x < M.length))] at root
  have := f.high
  have := f.left.high
  have alt : entry M 1 (a+u) ≤ entry M 1 a ∧
      (entry M 1 (a+u) < entry M 1 (x+u) ∨ entry M 1 (x+u) = entry M 1 x + 1) := by
    split at hd
    · rename_i guard
      have := (le1_window (by omega) (row_one guard)).mp guard _ (row_one guard)
        (Anc0.refl _) (by omega)
      omega
    omega
  exact ⟨hb,of_not_not (fun h => by have := J _ _ h (mem_children_iff.mp hb).2;omega),alt⟩


theorem VisiblePair.visible (hs : standard M) (f : VisiblePair M x a y u m)
    (fit : Fit M x a r u) (gap : HeartGap M x a r u) :
    FirstZero M a (a+m) (a+u) := by
  obtain ⟨ch,bot,le,_⟩ := f.drop hs fit gap
  have := f.left.old
  have := f.high
  exact ⟨f.child,by omega,f.high,f.top,
    empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),f.top]) f.empty,
    ch,bot,by omega⟩

variable {P : List T} {e : T}
theorem OldSlot.visible (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (gap : HeartGap M x a (r+1) u) (bl : b < M.length)
    (v : FinalReplay M x y b i a r u P) (f : OldSlot M x b i k a u m e)
    (lt : (valuation (M.take b)).v x < (valuation M).v a)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (empty : CL (M.take (a+u)) (a+m) = [])
    (fixed : (valuation (M.take (a+u))).v (a+m) = (valuation M).v (a+m)) :
    VisiblePair M x a b u m := by
  have inside := f.inside
  have al := gap.size
  have len := v.len
  have jl := (mem_children (cl_mem_children f.second)).2
  have sm := (rank_at_child h f.second).trans hr
  have ar := (output h hh jl sm).1
  have l := Sibling.take (i:=b) hs
  have xl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left := f.term.trans (o_cl_eq (consistent l.1 l.2) (hv _ bl).1.1 xl)
  have st := Sibling.take (i:=a+u) hs
  have old := o_cl_eq (consistent st.1 st.2) (hv _ al).1.1
    (by rw [List.length_take];omega : a+m < (M.take (a+u)).length)
  have right := growing_list hs hv (by omega : a+m < a+u) al (by
    intro eq
    have lo := f.inc
    rw [old,ar,fixed,eq,empty] at lo
    exact lt_irrefl _ lo)
  obtain ⟨path,full,fix⟩ := f.level hs hv h hh hr br zero gap len bl lt ab right fixed
  have above := f.tall.above
  rw [left,lev_psi] at above
  obtain ⟨mid,bot⟩ := v.target.high _ (cl_mem_children f.second) (by omega)
  refine ⟨?_,mid,bot,cl_mem_children f.second,right,empty,f.second,full,above,f.term.symm.trans_le f.high⟩
  obtain ⟨mid',bot'⟩ := br.high _ f.left_child (by omega)
  apply first_visible hs hv len bl f.left_child mid' bot' (by omega) path _ fix
  have copy := f.copy.symm
  rw [old,empty] at copy
  exact zero_of_copy (Sibling.take hs) (hv _ (by omega : x+u < M.length)).1.1
    (by rw [List.length_take];omega : x+m < (M.take (x+u)).length)
    (lt.trans (above.trans_eq fix.symm)) (F:=(valuation (M.take (a+u))).v (a+m)) copy


#print axioms OldSlot.visible
#print axioms VisiblePair.drop
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
