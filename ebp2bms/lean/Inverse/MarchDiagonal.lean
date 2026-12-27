import Inverse.MarchBox

/-! # Seeded diagonals at the end of a chain of pairs -/
namespace Ytosk.Inverse.March
open T Levels Forest Graft
open Stack (Tree Roots)
open Principal (standard)
open Mountain (upper row bare weight)
open Ramp (ridge prior)
open Port (core)
open Locate (Readable Line roundTrip)
variable {n k i j d r : Nat} {x y a b : T} {M N : Mat}

open Groups (liftBy)
open Levels (cap)

theorem parent (k : Nat) : par (cap (tail k) 2) 1 (tail k).length = some 0 := by
  let P := line (k+1)
  let N := cap (tail k) 2
  have ha : Atomic P := (line_read k).atomic
  have hl : 0 < P.length := List.length_pos_iff.mpr ha.1
  have he : N = P ++ [(1,1,1),(2,1,0)] := by simp [N,cap,tail,P]
  have he0 : col N 0 = (0,0,0) := rfl
  have he1 : col N P.length = (1,1,1) := by rw [he];exact Blocks.col_right P [(1,1,1),(2,1,0)] 0
  have he2 : col N (P.length+1) = (2,1,0) := by rw [he];exact Blocks.col_right P [(1,1,1),(2,1,0)] 1
  have h1 : par N 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col he1,e0_of_col he0]
    refine ⟨hl,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ hj',he,List.take_left]
    exact ha.2 _ hj hj'
  have h2 : par N 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col he2,e0_of_col he1]
    exact ⟨by omega,by decide,fun j h h' => by omega⟩
  rw [show (tail k).length = P.length+1 by simp [tail,P]]
  change par N 1 (P.length+1) = _
  rw [par,h2,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col he1,e1_of_col he2];omega),
    h1,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he0,e1_of_col he2];decide)]

theorem cap_eq (k : Nat) : line (k+2) = cap (tail k) 2 := after k

theorem cap_step (k n : Nat) : expand (line (k+2)) (n+1) =
    tail k ++ liftBy 2 (expand (line (k+2)) n) := by
  have hs := std (k+2)
  rw [cap_eq] at hs ⊢
  exact Pier.cap_step (parent _) hs _

theorem cap_zero (k : Nat) : expand (line (k+2)) 0 = [] := by
  have hs := std (k+2)
  rw [cap_eq] at hs ⊢
  rw [Pier.expand_cap (parent _) hs];rfl

def arg (k : Nat) := carry (k+1) (prior 0)
def diag (k n : Nat) := gamS z (arg k) (mark k) n

theorem big (k : Nat) : cof (arg k) = .big z := by
  rw [arg,carry,cof_app _ (show prior 0 ≠ z by decide)];rfl

theorem arg_seq (k : Nat) (x : T) : fs (arg k) x = carry (k+1) (upper x) := by
  rw [arg,carry,fs_app _ (show prior 0 ≠ z by decide)];rfl

theorem seed (k : Nat) : SeedOK z (arg k) z (mark k) := by
  have hs : Ramp.Soft (mulT ridge (k+1)) (arg k) := by
    refine ⟨(app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _)),?_⟩
    intro u c _ _ g hg
    exact .inl (comps_lt (mult_root _) _ (comps_mono (z_le _) hg)).le
  apply hs.seed (prior_ot _ _) (big k) le_rfl (mult_root _)
  rw [arg_seq];exact le_app_self _ _

theorem next_diag (k n : Nat) : diag k (n+1) = psi z (carry (k+1) (upper (diag k n))) z := by
  rw [diag,gamS,arg_seq];rfl

theorem diag_ot (k n : Nat) : isOT (diag k n) = true :=
  gamS_ot (prior_ot _ _) (big k) (lt_irrefl' _) (seed k) n

theorem cap_data (k n : Nat) : Data (expand (line (k+2)) (n+1)) (diag k n) := by
  induction n with
  | zero =>
    rw [cap_step,cap_zero,lift_nil,List.append_nil]
    exact ⟨before _,tail_roots k⟩
  | succ n ih =>
    have hn : expand (line (k+2)) (n+1) ≠ [] := by rw [cap_step,tail];simp
    have hs : standard (expand (line (k+2)) (n+2)) :=
      ⟨.exp _ (std _).1,expand_ne_SRO (std _).1 _⟩
    have ho := diag_ot k (n+1)
    rw [next_diag] at ho ⊢
    rw [cap_step,tail,List.append_assoc] at hs ⊢
    exact ⟨hs,(box_read ih hn (isOT_arg ho)).roots hs ho⟩

theorem cap_eval (k n : Nat) : evaluate (expand (line (k+2)) (n+1)) = diag k n :=
  (cap_data k n).roots.value (cap_data k n).std.1 (cap_data k n).std.2

theorem cap_bounds (k : Nat) : Remaining.At (line (k+2)) := by
  rw [Remaining.At,eval_line]
  refine ⟨prior_ot _ _,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [cap_eval]
  have hn : arg k ≠ z := fun h => by have := big k;rw [h] at this;contradiction
  have hdiag : DiagAt z (arg k) z (value (k+1)) := .here hn (big k) (lt_irrefl' _)
  have hl := hdiag.fs_le_fsD (Interval.gam_lower (big k) (mark k) (le_refl n))
  change _ ≤ fsD (psi z (arg k) z) _ at hl
  rw [fsD_here hn (big k)] at hl
  exact ⟨hl,(lhd_diag_seed (prior_ot _ _) (big k) (lt_irrefl' _) (seed k) n).1⟩

#print axioms cap_eval
#print axioms cap_bounds
end Ytosk.Inverse.March
