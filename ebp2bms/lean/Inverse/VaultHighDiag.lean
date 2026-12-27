import Inverse.VaultIterate

/-! # Reading the nested copies at positive height -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

namespace Diagonal
variable (d : Placed k L) (hk : 0 < k)
include d

theorem first (hs : standard (Groups.chain k L)) :
    Atomic (Groups.chain k L) ∧ March.Data (Groups.chain k L) (copy k L 0) := by
  have ha : Atomic (Groups.chain k L) := by
    by_cases hn : L = []
    · rw [hn,Groups.chain,show pieces [] = [] from rfl,List.append_nil,Groups.stem]
      exact ⟨List.length_pos_iff.mp (by simp [width];omega),
        fun i hi hl => Mlen_e0_pos (by simpa using hl) hi⟩
    exact Groups.atomic rfl hn d.1 hs.1 hs.2
  have hx : isOT (copy k L 0) = true := (large d).outer
  have hh : evaluate (Groups.chain k L) = copy k L 0 := by
    change _ = psi z (high L k 1) z
    rw [high,at_one]
    by_cases hn : L = []
    · rw [hn,Groups.chain,show pieces [] = [] from rfl,List.append_nil,(Strip.stem_data k).2.2]
      rfl
    exact (Groups.data rfl hn d.1 (d.arg_small.1.outer d.arg_small.2) hs.1 hs.2).2.2
  rw [Weak.atomic_root ha hs.1 hs.2] at hh
  rw [← hh]
  exact ⟨ha,hs,atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hh];exact hx)⟩

include hk
theorem link (hs : standard (matrix k L)) :
    par (matrix k L) 1 (Groups.chain k L).length = some 0 ∧ evaluate (matrix k L) = term k L := by
  have hc := consistent hs.1 hs.2
  have ch : Child [(2,1,0)] 1 := ⟨by decide,rfl,by intro i hi hi';simp at hi';omega⟩
  have f : Frame k L (matrix k L) (valuation (matrix k L)) 1 := frame d ch hc
  have hl : endAt k L + 1 = (matrix k L).length := by rw [matrix,List.length_append];rfl
  have hh : par (matrix k L) 1 (endAt k L) = some 0 := by
    have he : endAt k L + 1 = (endAt k L - 1) + 1 + 1 := by
      have := par_lt _ _ _ _ f.parent;omega
    rw [par,f.parent,he,climb,if_neg (by rw [e1_of_col f.read.atCol,e1_of_col f.extra];decide),
      f.root,climb,if_pos (by rw [e1_of_col f.initial.head,e1_of_col f.extra];decide)]
  refine ⟨hh,f.eval d hk hs hc (x:=Om one) ?_ (valid d hk (.inr rfl))⟩
  rw [(hc _ f.size).1,oRhs,(hc _ f.size).2,vRhs,e1_of_col f.extra,e2_of_col f.extra,
    if_neg (by decide : (1:Nat) ≠ 0),if_pos rfl,upg,if_pos (.inr (.inr hl)),hh,
    vOpt,f.initial.zero hc,children_last_nil hl]
  rfl

variable (hs : standard (matrix k L))
include hs
theorem matrix_step (n : Nat) :
    expand (matrix k L) (n+1) = Groups.chain k L ++ liftBy 2 (expand (matrix k L) n) :=
  Pier.cap_step (A:=Groups.chain k L) (d:=2) (link d hk hs).1 hs n

theorem step_zero : expand (matrix k L) 0 = [] :=
  Pier.expand_cap (A:=Groups.chain k L) (d:=2) (link d hk hs).1 hs 0

theorem copies (n : Nat) :
    Atomic (expand (matrix k L) (n+1)) ∧ March.Data (expand (matrix k L) (n+1)) (copy k L n) := by
  have std (i : Nat) : standard (expand (matrix k L) i) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have ht := std (n+1)
  induction n with
  | zero =>
    rw [matrix_step d hk hs,step_zero d hk hs,Woods.lift_nil,List.append_nil] at ht ⊢
    exact first d ht
  | succ n ih =>
    obtain ⟨ha,hd⟩ := ih (std _)
    rw [matrix_step d hk hs (n+1)] at ht ⊢
    have ho := copy_ot d hk (n+1)
    rw [copy_next] at ho ⊢
    exact insert d hk hd ha ht ho

theorem at_step (n : Nat) : evaluate (expand (matrix k L) (n+1)) = copy k L n := by
  have hd := (copies d hk hs n).2
  exact hd.roots.value hd.std.1 hd.std.2

theorem between (n : Nat) :
    fs (evaluate (matrix k L)) (natT n) < evaluate (expand (matrix k L) (n+2)) ∧
    evaluate (expand (matrix k L) (n+2)) < fs (evaluate (matrix k L)) (natT (n+1)) := by
  rw [(link d hk hs).2,at_step d hk hs,(limit d _).2,(limit d _).2]
  exact strict d (n+1)

theorem bounds : Remaining.At (matrix k L) := by
  have ho := valid d hk (.inr rfl)
  have h : ∀ n, fs (term k L) (natT n) < evaluate (expand (matrix k L) (n+2)) ∧
      evaluate (expand (matrix k L) (n+2)) < fs (term k L) (natT (n+1)) := by
    rw [← (link d hk hs).2];exact between d hk hs
  rw [Remaining.At,(link d hk hs).2]
  exact ⟨ho,fun n => ⟨n+2,le_rfl,(h n).1.le, (h n).2.trans (Normal.omega_ot ho (limit d 0).1 _).2⟩⟩

theorem no_match (i n : Nat) :
    evaluate (expand (matrix k L) i) ≠ fs (evaluate (matrix k L)) (natT n) := by
  have ho : cof (evaluate (matrix k L)) = .omega := by rw [(link d hk hs).2];exact (limit d 0).1
  rcases i with _|(_|j)
  · rw [step_zero d hk hs,(link d hk hs).2,(limit d _).2,advance d]
    exact (z_lt_psi _ _ _).ne
  · rw [at_step d hk hs,(link d hk hs).2,(limit d _).2,advance d]
    exact (first_lt ..).ne
  obtain ⟨ha,hb⟩ := between d hk hs j
  rcases Nat.lt_or_ge j n with hn|hn
  · exact (hb.trans_le ((Nested.increasing ho).monotone hn)).ne
  exact (((Nested.increasing ho).monotone hn).trans_lt ha).ne'

#print axioms bounds
#print axioms no_match
end Diagonal
end Ytosk.Inverse.Incline

