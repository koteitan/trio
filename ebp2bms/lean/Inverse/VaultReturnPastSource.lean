import Inverse.VaultReturnPastBound

/-! # Lift the final index comparison through an entire completed branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem StableFrame.compare_source (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a (r+1) u m) (bound : BranchBounds M x b a u m)
    (end' : u = q+1) (path : Anc0 M (x+m) (x+q)) (next : x+u ∈ children M x)
    (root : (valuation (M.take (x+u))).v x = (valuation (M.take b)).v x)
    (link : BranchStep M x i u ((valuation (M.take b)).v x) ((valuation M).v i))
    (same : HeartMatch M x i r u) (il : i+u < M.length)
    (oi : isOT ((valuation M).v i) = true) (oa : isOT ((valuation M).v a) = true)
    (ge : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (lt : (valuation M).v i < (valuation M).v a)
    (low : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q))
    (small : rk true (i+m) < rk true n) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  have := f.len
  have := f.size
  have := f.inside
  have := (mem_children f.left).1
  have hs := Sibling.take (i:=b) H.std
  have prior := prior_part hv b
  have good := (hv b f.size).1.1
  have room : x+q+1 < (M.take b).length := by rw [List.length_take];omega
  have take : (M.take b).take (x+q+1) = M.take (x+u) := by
    rw [List.take_take,min_eq_left (by omega),show x+q+1 = x+u by omega]
  have ex : Broad.BranchExit (M.take b) x (x+m) (x+q) := by
    refine ⟨?_,anc0_to_take path (by omega),?_⟩
    · rw [children_take,List.mem_filter];exact ⟨f.left,decide_eq_true (by omega)⟩
    rw [children_take,List.mem_filter,show x+q+1=x+u by omega]
    exact ⟨next,decide_eq_true f.len⟩
  obtain ⟨_,d,rfl,map⟩ := link
  rw [show x+d+q = x+q+d by omega] at low
  rw [show x+d+m = x+m+d by omega] at small ⊢
  have len : x+q+1+d = x+d+u := by omega
  have cmp : Broad.BranchBound (M.take b) M x (x+m) (x+q) d := by
    refine ⟨hs,prior,good,H.std,hv,ex,room,by omega,by rw [take,len];exact map,
      by rw [take,root],ge,low,?_,?_⟩
    · intro j sub nb
      have := ex.bounded room sub
      have clear : TNB (M.take (x+u)) j := by
        intro y hp e
        rw [par_take _ _ _ (by omega)] at hp
        have := par_lt _ _ _ _ hp
        apply nb y (by rw [par_take _ _ _ (by omega),hp])
        rw [col_take _ (by omega),bump_take _ (by omega)] at e ⊢
        exact e
      rw [take,len]
      exact bound.still H.std hv f root map oi oa ge lt (anc0_of_take sub) (by omega) clear
    intro j k path jk le par gt
    exact same.rise_child f.len.le ((Nat.le_add_right _ _).trans path.le) jk (by omega) par gt
  apply cmp.compare H h hh _ _ small
  · rw [← ex.list_eq room hs prior (.refl _),take];exact f.seen
  intro j par e
  rw [(mem_children_iff.mp ex.child).2] at par
  cases par
  have := bump_e1 e
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
  have := (f.source.high _ f.left (by omega)).1
  omega


#print axioms StableFrame.compare_source
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
