import Inverse.SpireForest

/-! # The first index-two argument over a general scope -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (initial)
variable {d : Nat} {M L P : Mat} {x y b : T} {a : Stage d} {c : Scope d}

theorem expand_pair (P : Mat) (c : Scope d) (n : Nat) :
    expand (P ++ c.part (pair d)) n = P ++ c.part (chain d n) := by
  simpa [Scope.part,List.append_assoc] using pair_seq (P ++ (c.f.fixed ++ c.left)) d n

theorem eval_pair (c : Scope d) (b : T) (n : Nat) :
    cof (c.val b apex) = .omega ∧ fs (c.val b apex) (natT n) = c.val b (height (n+1)) := by
  have h := c.lim b (by decide : apex ≠ z) (apex_seq n).1 n
  rw [(apex_seq n).2] at h
  exact h

theorem rows (hc : a.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hs : standard (P ++ c.part (pair d))) (ho : isOT (c.val b apex) = true) (n : Nat) :
    After.Closed P (expand (P ++ c.part (pair d)) (n+1)) (c.arg b (height (n+1))) := by
  have ht : standard (expand (P ++ c.part (pair d)) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have hv := (Normal.omega_ot ho (eval_pair c b n).1 n).1
  rw [(eval_pair c b n).2] at hv
  rw [expand_pair] at ht ⊢
  exact (all_heights d (n+1)).win a c hc s hb ht hv

theorem universal_pair (d : Nat) : Universal d (pair d) apex := by
  refine ⟨pair_prefix _,?_⟩
  intro a c hc P b s hb hs ho
  let D : trio.State := ⟨P ++ c.part (pair d),hs⟩
  obtain ⟨ha,_,hr⟩ := c.data s (pair_prefix d) hs ho
  have hl : TRIO.seqlex (expand D.1 0) (expand D.1 1) := by
    change TRIO.seqlex (expand (P ++ c.part (pair d)) 0) (expand (P ++ c.part (pair d)) 1)
    rw [expand_pair,expand_pair,chain_succ]
    simp only [show chain d 0 = [] from rfl,Scope.part,List.append_nil,
      ← List.append_assoc]
    exact TRIO.seqlex_prefix (by simp) _
  have hh := rows hc s hb hs ho
  have ht : Tree D.1 (c.val b apex) := by
    apply Levels.offset (D:=D) ha.1 hr (eval_pair c b 0).1 hl
    intro n
    rw [(eval_pair c b n).2]
    exact (hh n).seed.tree
  have hseed := c.seed s (pair_prefix d) ht
  refine ⟨hseed,Low.Range.step hs ha.1 (Low.Range.seed hseed.seed) ?_⟩
  rintro (_|n)
  · intro E he hp hu
    exact (hh 0).range E he hp (fun h => hu (TRIO.seqlex_trans hl h))
  exact (hh n).range

def base := Scope.root initial
def summit : trio.State := ⟨Canopy.roof.1 ++ base.part (pair 2),Locate.accepts_iff.mp (by decide)⟩
def ceiling := base.val Inlay.arg apex

theorem member : first.mem base := ⟨initial,rfl⟩

theorem full : After.Closed Canopy.roof.1 summit.1 (base.arg Inlay.arg apex) :=
  (universal_pair 2).win first base member Canopy.large.toBase le_rfl summit.2 (by decide)

theorem summit_tree : Tree summit.1 ceiling := full.seed.tree

theorem full_range : Low.Range Witness.highM.1 summit.1 :=
  Canopy.full_range.trans full.range

theorem eval_child (n : Nat) :
    evaluate (expand summit.1 (n+1)) = fs ceiling (natT n) := by
  have h := rows member Canopy.large.toBase le_rfl summit.2 (by decide) n
  exact h.seed.tree.eval.trans (eval_pair base Inlay.arg n).2.symm

#print axioms universal_pair
#print axioms summit_tree
#print axioms full_range
#print axioms eval_child
end Ytosk.Inverse.Spire
