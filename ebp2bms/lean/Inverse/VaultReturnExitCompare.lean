import Inverse.VaultReturnBranchStill

/-! # An ordered exit bounds the whole aligned summand -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem exit_compare (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n)
    (ex : BranchExit (M.take b) x (x+m) (x+q))
    (bl : b < M.length) (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0)
    (link : BranchStep M x i (q+1) ((valuation (M.take b)).v x) ((valuation M).v i))
    (same : HeartMatch M x i r u) (inside : q < u) (len : x+u < b) (il : i+u < M.length)
    (u' : isOT ((valuation M).v i) = true)
    (ge : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (abs : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (lo : (valuation M).v i < (valuation (M.take b)).v (x+m))
    (hn : CL (M.take b) (x+m) ≠ [])
    (low : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (i+q))
    (small : rk true (i+m) < rk true n) :
    (valuation (M.take b)).o (x+m) ≤ (valuation M).o (i+m) := by
  obtain ⟨_,d,rfl,f⟩ := link
  rw [← Nat.add_assoc,← Nat.add_assoc,show x+d+q+1 = x+q+1+d by omega] at f
  rw [show x+d+q = x+q+d by omega] at low
  rw [show x+d+m = x+m+d by omega] at small ⊢
  have hs := Sibling.take (i:=b) H.std
  have prior := prior_part hv b
  have good := (hv b bl).1.1
  have high := br.take (by omega : b-1 < b)
  have hz : entry (M.take b) 2 x = 0 := by rw [entry_take M 2 (by omega),zero]
  have room : x+q+1 < (M.take b).length := by rw [List.length_take];omega
  have := ex.path.le
  have child := ex.child
  have := (mem_children child).1
  obtain ⟨mid,top⟩ := high.high _ child (by omega)
  have root := read_prefix hs prior (by omega : x+m < x+q+1) (mem_children child).1 room.le
    (.inl (by rw [par_take _ 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp child).2 (by omega)))
  have bound : BranchBound (M.take b) M x (x+m) (x+q) d := by
    have copy : BranchMap ((M.take b).take (x+q+1)) (M.take (x+q+1+d)) x d
        ((valuation (M.take b)).v x) ((valuation M).v (x+d)) := by
      rw [List.take_take,min_eq_left (by omega)];exact f
    refine ⟨hs,prior,good,H.std,hv,ex,room,by omega,copy,root,ge,low,?_,?_⟩
    · exact fun _ path nb => ex.aligned room hs prior good high (by omega) hz u' ge abs lo hn copy path nb
    intro j k path lt le par gt
    exact same.rise_child len.le ((Nat.le_add_right _ _).trans path.le) lt (by omega) par gt
  apply bound.compare H h hh hn _ small
  intro j par e
  rw [(mem_children_iff.mp child).2] at par
  cases par
  have := bump_e1 e
  omega


#print axioms exit_compare
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
