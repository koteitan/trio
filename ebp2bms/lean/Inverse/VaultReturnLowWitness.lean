import Inverse.VaultReturnLowPath

/-! # The surviving output comparison sits at a lower rank and ends on the shared path -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure LowWitness (M : Mat) (rk : Bool → Nat → Nat) (x b a u m l : Nat) : Prop where
  late : m+1 < l
  old : l < u
  path : Anc0 M (a+l) (a+u-1)
  low : entry M 1 (x+l) ≤ entry M 1 x
  zero : entry M 2 (a+l) = 0
  sub : rk true (a+l) < rk false (a+m)
  gain : (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)
  rev : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)

variable {E : T} {z : Nat}

theorem LowFrame.witness (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (sharp : Sharp M rk (rk false (a+m)))
    (f : LowFrame M p n rk x b a r u m)
    (slot : OldSlot M x b i k a u z E) (le : z ≤ m) :
    ∃ l, LowWitness M rk x b a u m l := by
  obtain ⟨c,hc,j,hj,inc,rev⟩ := f.gain H hv h hh hr sharp
  obtain ⟨left,right⟩ := f.under H.std hv hc
  have cl := (mem_children hc).1
  have jl := (mem_children hj).2
  have := (mem_children hj).1
  rw [List.length_take] at jl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  rw [← (f.unshifted H.std hv hc hj).1] at inc
  have eq : x+l+(a-x) = a+l := by have := f.before;omega
  rw [eq] at inc rev
  have child : a+l ∈ children (M.take (a+u)) (c+(a-x)) := by
    rw [f.row hc,← eq];exact List.mem_map_of_mem hj
  rw [children_take,List.mem_filter] at child hj
  have low := (front_of H.std left.1 left.2 hj.1).2.trans f.ceiling
  refine ⟨l,by omega,by omega,?_,low,grand_zero H.std right.1 right.2 child.1,
    f.rank.rank h right child.1,inc,rev⟩
  have le' : entry M 1 (a+l) ≤ entry M 1 a := by
    have := (front_of H.std right.1 right.2 child.1).2
    have := f.ceiling
    have := f.middle
    have := f.gap.same.base f.gap.pos (by have := f.len;have := f.size;omega)
    omega
  apply grand_path H.std hv f.gap.size f.target f.right right child.1 (by omega) le' inc
  obtain ⟨R,e⟩ := slot.right
  have ord := cl_sorted (M.take (a+u)) a
  rw [e] at ord ⊢
  intro v hv'
  rcases List.mem_append.mp hv' with mem|mem
  · have := (List.pairwise_append.mp ord).2.2 v mem (a+z) (by simp)
    omega
  rw [List.mem_singleton.mp mem]
  omega


#print axioms LowFrame.witness
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
