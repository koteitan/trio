import Inverse.VaultReturnHeartAdvance

/-! # Changing the level of a high prefix and locating a forced rewrite -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L R : List T} {V W w e : T}

theorem row_truncate (h : Row (P ++ L)) : Row P :=
  ⟨fun _ hx => h.1 _ (List.mem_append_left _ hx),(List.pairwise_append.mp h.2).1⟩

theorem row_level (h : Row (P ++ [psi w e z])) (v : V < w) :
    ∀ x ∈ P ++ [psi w e z], V < lev x := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact v.trans_le (lev_le_of_le ((List.pairwise_append.mp h.2).2.2 _ hx _ List.mem_cons_self))
  rw [List.mem_singleton.mp hx]
  exact v

theorem row_step (h : Row (P ++ [psi w e z])) (v : V < w) (u : W < w) :
    spArg V z (sumN (P ++ [psi w e z])) = step W (spArg W z (sumN P)) w e z := by
  have eq : spArg V z (sumN (P ++ [psi w e z])) = spArg W z (sumN (P ++ [psi w e z])) := by
    apply spArg_level
    intro x hx
    have hm := summands_sumN_sub h.1 x hx
    exact ⟨row_level h v _ hm,row_level h u _ hm⟩
  rw [eq,(row_append (a:=W) h).2,sumN_singleton ((row_append (a:=W) h).1.1 _ List.mem_cons_self)]
  rfl

/-- The left row wins before its end, allowing a proper right prefix. -/
def Outrun (L R : List T) :=
  (∃ x l, L = R ++ x::l) ∨
  ∃ P l r y x, L = P ++ y::l ∧ R = P ++ x::r ∧ x < y

theorem Outrun.rewrite (hl : Row L) (hr : Row R) (wins : Outrun L R)
    (hit : spArg V z (sumN L) ≤ spArg V z (sumN R)) :
    ∃ P l r w e x u b, L = P ++ psi w e z::l ∧ R = P ++ x::r ∧
      x < psi w e z ∧ psi u b z ∈ x::r ∧ V ≤ u ∧ u < w ∧
      step V (spArg V z (sumN P)) w e z ≤ b := by
  rcases wins with ⟨x,l,rfl⟩|⟨P,l,r,y,x,rfl,rfl,lt⟩
  · obtain ⟨_,w,e,rfl⟩ := hl.1 x (by simp)
    exact (hit.not_gt (Divergence.compare hl hr ⟨R,l,[],w,e,rfl,by simp,by intro _ _ hm;cases hm⟩)).elim
  obtain ⟨_,w,e,rfl⟩ := hl.1 y (by simp)
  by_contra! no
  apply hit.not_gt
  apply Divergence.compare hl hr
  refine ⟨P,l,x::r,w,e,rfl,rfl,of_first (row_append (a:=V) hr).1 lt ?_⟩
  intro u b hm _ ge low
  exact no P l r w e x u b rfl rfl lt hm ge low


#print axioms row_step
#print axioms Outrun.rewrite
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
