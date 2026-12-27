import Inverse.VaultTagDiag

/-! # Reading every copy of 000 111 (211 + payload)* 210 -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

namespace Diagonal
open Groups (liftBy)

theorem matrix_step (h : Placed 0 L) (hs : standard (matrix L)) (n : Nat) :
    expand (matrix L) (n+1) = stem L ++ liftBy 2 (expand (matrix L) n) :=
  Pier.cap_step (A:=stem L) (d:=2) (link h hs).1 hs n

theorem step_zero (h : Placed 0 L) (hs : standard (matrix L)) :
    expand (matrix L) 0 = [] := by
  have hh := Pier.expand_cap (A:=stem L) (d:=2) (link h hs).1 hs 0
  exact hh

theorem first (h : Placed 0 L) (hs : standard (stem L)) :
    Atomic (stem L) ∧ March.Data (stem L) (wrap L z) := by
  have hd : Valid [L] := fun l hl => by rw [List.mem_singleton.mp hl];exact h
  have he : line [L] = stem L := by simp [line,tape,stem]
  have hs' : standard (line [L]) := he.symm ▸ hs
  have ha := (clean hd (consistent hs'.1 hs'.2)).atomic (by simp [line])
  have hx : isOT (wrap L z) = true := (h.arg_small.1.outer h.arg_small.2).outer
  have hh := argument hd (he.symm ▸ hs)
  rw [he,List.map_singleton,sumN_single (isOT_om.mpr (Layers.single h).1)] at hh
  rw [he] at ha
  have hu : evaluate (stem L) = wrap L z := by
    rw [Weak.eval_atomic ha hs.1 hs.2,hh,Om,← sp_eq_spArg,sp_fold _ z hx];rfl
  rw [Weak.atomic_root ha hs.1 hs.2] at hu
  rw [← hu]
  exact ⟨ha,hs,Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hu];exact hx)⟩

theorem copies (h : Placed 0 L) (hs : standard (matrix L)) (n : Nat) :
    Atomic (expand (matrix L) (n+1)) ∧
      March.Data (expand (matrix L) (n+1)) (seq L (n+1)) := by
  have std (i : Nat) : standard (expand (matrix L) i) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have ht := std (n+1)
  induction n with
  | zero =>
    rw [matrix_step h hs,step_zero h hs,Woods.lift_nil,List.append_nil] at ht ⊢
    rw [advance h]
    exact first h ht
  | succ n ih =>
    obtain ⟨ha,hd⟩ := ih (std _)
    have hv := (Normal.omega_ot (valid h) (limit h (n+1)).1 (n+1)).1
    rw [(limit h _).2,advance h (n+1)] at hv
    rw [matrix_step h hs (n+1)] at ht ⊢
    rw [advance h (n+1)]
    exact Tags.insert h hd ha ht hv

theorem step_eval (h : Placed 0 L) (hs : standard (matrix L)) (n : Nat) :
    evaluate (expand (matrix L) (n+1)) = fs (term L) (natT n) := by
  have hd := (copies h hs n).2
  exact (hd.roots.value hd.std.1 hd.std.2).trans (limit h n).2.symm

theorem exact (h : Placed 0 L) (hs : standard (matrix L)) (i n : Nat) :
    evaluate (expand (matrix L) i) = fs (evaluate (matrix L)) (natT n) ↔ i = n+1 := by
  rw [(link h hs).2]
  cases i with
  | zero =>
    rw [step_zero h hs,(limit h n).2,advance h]
    exact iff_of_false (z_lt_psi _ _ _).ne (by omega)
  | succ i =>
    rw [step_eval h hs,Nat.succ.injEq]
    exact (Nested.increasing (limit h 0).1).injective.eq_iff

theorem bounds (h : Placed 0 L) (hs : standard (matrix L)) : Remaining.At (matrix L) := by
  rw [Remaining.At,(link h hs).2]
  refine ⟨valid h,fun n => ⟨n+2,le_rfl,?_⟩⟩
  rw [step_eval h hs (n+1)]
  exact ⟨(Nested.increasing (limit h 0).1 (Nat.lt_succ_self n)).le,
    (Normal.omega_ot (valid h) (limit h 0).1 _).2⟩

#print axioms exact
#print axioms bounds
end Diagonal
end Tags
end Ytosk.Inverse.Vault
