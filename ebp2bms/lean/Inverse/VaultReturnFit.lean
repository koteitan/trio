import Inverse.VaultReturnShCompose

/-! # The first difference along a succession of returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Fit (M : Mat) (i j r t : Nat) : Prop where
  before : i < j
  depth : entry M 0 i ≤ entry M 0 j
  pos : 0 < t
  size : j+t ≤ M.length
  same : HeartMatch M i j r t
  stop : j+t = M.length ∨ HeartGap M i j r t

theorem plain_match (hd : entry M 0 i ≤ entry M 0 j) :
    HeartMatch M i j 0 t ↔ Aligned M i j t := by
  unfold HeartMatch Aligned
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [col_eq_entries]
  simp only [heartCol,ite_self,Nat.add_zero,Prod.mk.injEq]
  omega

theorem RiseStep.fit (hs : standard M) (f : RiseStep M i a q) : ∃ u, Fit M i a q u := by
  rcases f with ⟨rfl,f,_⟩|⟨rfl,f⟩
  · obtain ⟨ia,hl⟩ := mem_children f.child
    have hd := (anc0_e0_lt f.path ia.ne).le
    rcases f.compare hs with full|⟨t,g⟩
    · exact ⟨_,ia,hd,by omega,by omega,(plain_match hd).mpr full,.inl (by omega)⟩
    have eq := (plain_match hd).mpr g.same
    refine ⟨_,ia,hd,g.pos,g.size.le,eq,.inr ⟨g.pos,g.size,eq,?_⟩⟩
    simpa only [heartCol,ite_self,Nat.add_zero,translateCol] using g.drop
  have hd := (anc0_e0_lt f.path f.before.ne).le
  have := f.guard.2.1
  rcases f.compare hs with full|⟨t,g⟩
  · exact ⟨_,f.before,hd,by omega,by omega,full,.inl (by omega)⟩
  exact ⟨_,f.before,hd,g.pos,g.size.le,g.same,.inr g⟩

theorem Fit.join (g : Fit M i j r t) (f : Fit M j k q u) :
    Fit M i k (r+q) (min t u) := by
  have := g.before
  have := f.before
  have := g.pos
  have := g.size
  have := f.pos
  have := f.size
  have short : HeartMatch M j k q (min t u) := fun _ h => f.same _ (by omega)
  have same := g.same.join short g.depth f.depth (by omega) (by omega) (by omega)
  refine ⟨by omega,g.depth.trans f.depth,by omega,by omega,same,?_⟩
  by_cases end' : k + min t u = M.length
  · exact .inl end'
  right
  rcases lt_trichotomy t u with lt|eq|gt
  · rw [min_eq_left lt.le] at short ⊢
    have gap := g.stop.resolve_left (by omega)
    exact gap.join short g.depth f.depth (by omega) g.pos (by omega) le_rfl
      (.inr (f.same _ lt)) (.inl rfl)
  · subst u
    simp only [min_self] at end' ⊢
    have gap := g.stop.resolve_left (by omega)
    have cut := f.stop.resolve_left end'
    exact gap.join f.same g.depth f.depth (by omega) f.pos cut.size le_rfl
      (.inl cut.drop) (.inl rfl)
  rw [min_eq_right gt.le] at end' same ⊢
  have cut := f.stop.resolve_left end'
  refine ⟨cut.pos,cut.size,same,?_⟩
  rw [← g.same.column g.depth f.depth gt (by omega) (by omega)]
  exact cut.drop


#print axioms RiseStep.fit
#print axioms Fit.join
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
