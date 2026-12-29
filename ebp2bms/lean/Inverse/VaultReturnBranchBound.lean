import Inverse.VaultReturnBranchPath

/-! # Old slots and unchanged indices in the completed branches -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure BranchBound (N M : Mat) (x i c d : Nat) : Prop where
  left : standard N
  valid : Prior N
  good : Good3 N (valuation N)
  right : standard M
  prior : Prior M
  exit : BranchExit N x i c
  room : c+1 < N.length
  len : c+1+d < M.length
  link : BranchMap (N.take (c+1)) (M.take (c+1+d)) x d ((valuation N).v x) ((valuation M).v (x+d))
  equal : (valuation (N.take (c+1))).v x = (valuation N).v x
  mono : (valuation N).v x ≤ (valuation M).v (x+d)
  low : (valuation N).v c ≤ (valuation M).v (c+d)
  still : ∀ j, Anc0 N i j → TNB N j →
    ((valuation (N.take (c+1))).o j = (valuation N).o j →
      (valuation (M.take (c+1+d))).o (j+d) = (valuation N).o j) ∧
    ((valuation (N.take (c+1))).v j = (valuation N).v j →
      (valuation (M.take (c+1+d))).v (j+d) = (valuation N).v j)
  rise : ∀ j k, Anc0 N i j → j < k → k ≤ c → par N 0 k = some j → entry N 1 j < entry N 1 k →
    entry M 1 (j+d) < entry M 1 (k+d)

variable {N : Mat}
namespace BranchBound
variable (f : BranchBound N M x i c d)
include f

theorem limits (path : Anc0 N i j) : x < j ∧ j ≤ c ∧ j < (N.take (c+1)).length ∧ j+d < M.length := by
  have := f.room
  have := f.len
  have := f.exit.bounded f.room path
  have := (mem_children f.exit.child).1.trans_le path.le
  rw [List.length_take];omega

theorem row (path : Anc0 N i j) :
    CL (M.take (c+1+d)) (j+d) = (CL N j).map (· + d) := by
  obtain ⟨a,_,b,_⟩ := f.limits path
  rw [f.link.cl j a b,f.exit.list_eq f.room f.left f.valid path]

theorem children_eq (path : Anc0 N i j) :
    children (M.take (c+1+d)) (j+d) = (children N j).map (· + d) := by
  obtain ⟨a,_,b,_⟩ := f.limits path
  rw [f.link.kids j a b,f.exit.closed f.room path]

theorem child (path : Anc0 N i j) (hk : k ∈ children N j) : k+d ∈ children M (j+d) := by
  have h : k+d ∈ children (M.take (c+1+d)) (j+d) := by
    rw [f.children_eq path];exact List.mem_map_of_mem hk
  rw [children_take,List.mem_filter] at h
  exact h.1

theorem shape (path : Anc0 N i j) (hk : k ∈ children N j) (eq : col N k = bump N j) :
    col M (k+d) = bump M (j+d) := by
  obtain ⟨a,l,b,_⟩ := f.limits path
  have := (f.limits (path.trans (anc0_of_child hk))).2.1
  have e := f.link.bump j a b k (by rw [f.exit.closed f.room path];exact hk)
    (by rw [col_take N (by omega),bump_take N (by omega),eq])
  rwa [col_take M (by omega),bump_take M (by omega)] at e

theorem fixed (path : Anc0 N i j) (nb : TNB N j) (hn : CL N j ≠ []) :
    (valuation N).v j = (valuation M).v (j+d) := by
  obtain ⟨a,A,eq⟩ := List.exists_cons_of_ne_nil hn
  have e := f.row path
  rw [eq,List.map_cons] at e
  have v := f.exit.list_eq f.room f.left f.valid path
  rw [eq] at v
  have one := (extend f.left f.valid f.room.le (A:=[]) v).choose_spec.2.2
  have two := (extend f.right f.prior f.len.le (A:=[]) e).choose_spec.2.2
  exact ((f.still j path nb).2 one.symm).symm.trans two.symm

theorem previous (path : Anc0 N i j) {A : List Nat} (he : CL N j = A ++ [k]) :
    ∃ R, CL M (j+d) = A.map (· + d) ++ (k+d)::R ∧
      (A.map (· + d)).map (valuation M).o = A.map (valuation N).o := by
  have eq := f.row path
  rw [he,List.map_append,List.map_singleton] at eq
  obtain ⟨R,e,h,_⟩ := extend f.right f.prior f.len.le eq
  have old := (extend f.left f.valid f.room.le
    ((f.exit.list_eq f.room f.left f.valid path).trans he)).choose_spec.2.1
  refine ⟨R,e,?_⟩
  rw [h,List.map_map]
  apply List.map_congr_left
  intro a ha
  have mem : a ∈ CL N j := by rw [he]; exact List.mem_append_left _ ha
  have ch := cl_mem_children mem
  have nb : TNB N a := by
    intro t hp
    rw [(mem_children_iff.mp ch).2] at hp
    cases hp
    exact (show Counted N j a from of_decide_eq_true (List.mem_filter.mp mem).2).1
  apply (f.still _ (path.trans (anc0_of_child ch)) nb).1
  obtain ⟨B,D,rfl⟩ := List.append_of_mem ha
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at old
  exact (prefix_slot old (by simp)).2.symm
end BranchBound


#print axioms BranchBound.fixed
#print axioms BranchBound.previous
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
