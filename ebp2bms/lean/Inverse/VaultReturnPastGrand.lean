import Inverse.VaultReturnPastWeight

/-! # A bump grandchild is a smaller call with the same bounds -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


open BumpAt

theorem PastNode.grand (hs : standard M) (pt : PastNode M x u m l)
    (under : Under (M.take (x+u)) (x+l) j) (ch : x+q ∈ children (M.take (x+u)) j) :
    PastNode M x u m q := by
  have sub := (anc0_of_child under.1).trans (anc0_of_child ch)
  have path := anc0_of_take sub
  have size := (mem_children ch).2
  rw [List.length_take] at size
  refine ⟨pt.path.trans path,by omega,fun ha => pt.off (path.trans ha),?_⟩
  intro i _ eq
  have := grand_zero (Sibling.take hs) under.1 under.2 ch
  have : entry (M.take (x+u)) 2 (x+q) = 1 := e2_of_col eq
  omega

theorem PastNode.grand_rank (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (pt : PastNode M x u m l)
    (pos : entry M 1 (a+l) ≠ 0) (top : entry M 2 (a+l) ≠ 0)
    (under : Under (M.take (x+u)) (x+l) j) (ch : k ∈ children (M.take (x+u)) j) :
    rk true (k+(a-x)) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have ln : x+l < (M.take (x+u)).length := by rw [List.length_take];omega
  obtain ⟨lj,jl⟩ := mem_children under.1
  have peer : j+(a-x) ∈ children (M.take (a+u)) (a+l) := by
    rw [← show x+l+(a-x)=a+l by omega,f.link.kids _ (by omega) ln]
    exact List.mem_map_of_mem under.1
  have sub : k+(a-x) ∈ children (M.take (a+u)) (j+(a-x)) := by
    rw [f.link.kids _ (by omega) jl]
    exact List.mem_map_of_mem ch
  have eq := f.link.bump _ (by omega) ln j under.1 under.2
  have jl' := (mem_children peer).2
  rw [List.length_take] at jl'
  rw [show x+l+(a-x)=a+l by omega,col_take M (by omega),bump_take M (by omega)] at eq
  rw [children_take,List.mem_filter] at peer sub
  exact ((h.rank _ (by omega : a+l < M.length)).2.2 pos).2.2 top _ peer.1 eq _ sub.1

theorem PastNode.last_grand (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (sm : rk false (a+l) < rk true n)
    (pos : entry M 1 (a+l) ≠ 0) (top : entry M 2 (a+l) ≠ 0)
    (bot : entry M 2 (x+l) = 1)
    (under : Under (M.take (x+u)) (x+l) j) (ch : k ∈ children (M.take (x+u)) j)
    (gt : (valuation M).o (k+(a-x)) < (valuation (M.take b)).o k) :
    (∃ A, children (M.take (x+u)) (x+l) = A ++ [j]) ∧
    (∃ B, children (M.take (x+u)) j = B ++ [k]) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have := H.len
  have := (mem_children under.1).1
  have := (mem_children ch).1
  have kl := (mem_children ch).2
  rw [List.length_take] at kl
  have small := (pt.grand_rank h f pos top under ch).trans sm
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have child := pt.grand H.std under ch
  have base := (bound _ child.path (by omega) child.nb).1
  have prior := prior_le H.std hv (by omega : x+q+(a-x) < a+u) (by omega : a+u ≤ p) (by omega)
  have inc := base.le.trans_lt (prior.trans_lt (((grow H h hh (by omega : x+q+(a-x) < p)).1 small).trans_lt gt))
  have take : (M.take b).take (x+u) = M.take (x+u) := by rw [List.take_take,min_eq_left f.len.le]
  have tj : entry (M.take (x+u)) 2 j ≠ 0 := by
    have e : entry (M.take (x+u)) 2 j = 1 := e2_of_col under.2
    omega
  have tl : entry (M.take (x+u)) 2 (x+l) ≠ 0 := by rw [entry_take M 2 (by omega),bot];decide
  have sub := under.1
  have size : x+u ≤ (M.take b).length := by rw [List.length_take];omega
  rw [← take] at tl tj sub ch inc ⊢
  exact ⟨grew_last (Sibling.take H.std) (prior_part hv b) size tl sub (anc0_of_child ch) (by omega) inc,
    grew_last (Sibling.take H.std) (prior_part hv b) size tj ch (.refl _) (by omega) inc⟩


#print axioms PastNode.last_grand
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
