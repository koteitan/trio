import Inverse.VaultReturnInnerCopies

/-! # A relation on matched segments closed under recentering and composition -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



/-- The middle increment is nonnegative and can only decrease along a
depth branch. It remains constant along a middle-parent chain. -/
structure Layer (M : Mat) (x y t : Nat) : Prop where
  before : x ≤ y
  size : y+t ≤ M.length
  depth : ∀ q, q < t →
    entry M 0 (y+q) + entry M 0 x = entry M 0 (x+q) + entry M 0 y
  bot : ∀ q, q < t → entry M 2 (y+q) = entry M 2 (x+q)
  mid : ∀ q, q < t → entry M 1 (x+q) ≤ entry M 1 (y+q)
  weak : ∀ i j, j < t → Anc0 M (x+i) (x+j) →
    entry M 1 (y+j) + entry M 1 (x+i) ≤ entry M 1 (x+j) + entry M 1 (y+i)
  along : ∀ i j, j < t → TRIO.le1 M (x+i) (x+j) →
    entry M 1 (y+j) + entry M 1 (x+i) = entry M 1 (x+j) + entry M 1 (y+i)

theorem HeartMatch.layer (f : HeartMatch M x y r t) (le : x ≤ y) (len : y+t ≤ M.length) :
    Layer M x y t := by
  refine ⟨le,len,?_,fun q h => e2_of_col (f q h),?_,?_,?_⟩
  · intro q h
    have eq := f.depth (by omega : 0 < t)
    simp only [Nat.add_zero] at eq
    have := f.depth h
    omega
  · intro q h
    rw [f.middle h];omega
  · intro i j h path
    have := path.le
    rw [f.middle h,f.middle (by omega : i < t)]
    by_cases g : TRIO.le1 M x (x+j)
    · have sub := anc_between (row_one g) (x+i) (by omega) path.le
      have gd := (le1_window (by omega) sub).mpr
        (fun _ a b e => (le1_window g.2.1 (row_one g)).mp g _ a (b.trans path) e)
      rw [if_pos g,if_pos gd];omega
    rw [if_neg g];omega
  intro i j h guard
  have path := row_one guard
  have := path.le
  rw [f.middle h,f.middle (by omega : i < t)]
  have iff' : TRIO.le1 M x (x+j) ↔ TRIO.le1 M x (x+i) := by
    refine ⟨fun g => ?_,fun g => middle_link g guard⟩
    have sub := anc_between (row_one g) (x+i) (by omega) path.le
    exact (le1_window (by omega) sub).mpr
      (fun _ a b e => (le1_window g.2.1 (row_one g)).mp g _ a (b.trans path) e)
  by_cases g : TRIO.le1 M x (x+j)
  · rw [if_pos g,if_pos (iff'.mp g)];omega
  rw [if_neg g,if_neg (mt iff'.mpr g)];omega

namespace Layer
variable (f : Layer M x y t)
include f

theorem anc (h : j < t) (ij : i ≤ j) :
    Anc0 M (x+i) (x+j) ↔ Anc0 M (y+i) (y+j) := by
  have di := f.depth i (by omega)
  constructor
  · intro a
    apply path_of_depth (by omega)
    intro k hk kl
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ k)
    have := f.depth q (by omega)
    have := anc0_interval a (x+q) (by omega) (by omega)
    omega
  intro a
  apply path_of_depth (by omega)
  intro k hk kl
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have := f.depth q (by omega)
  have := anc0_interval a (y+q) (by omega) (by omega)
  omega

theorem guard (h : j < t) (ij : i ≤ j) :
    TRIO.le1 M (x+i) (x+j) ↔ TRIO.le1 M (y+i) (y+j) := by
  have := f.size
  have := f.before
  constructor
  · intro gd
    have p := (f.anc h ij).mp (row_one gd)
    apply (le1_window (by omega) p).mpr
    intro k sub path ne
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by have := sub.le;omega : y ≤ k)
    have := path.le
    have := sub.le
    have left := (f.anc h (by omega : q ≤ j)).mpr path
    have head := (f.anc (by omega : q < t) (by omega : i ≤ q)).mpr sub
    have parent := (le1_window (by omega) head).mpr
      (fun _ a b e => (le1_window gd.2.1 (row_one gd)).mp gd _ a (b.trans left) e)
    have := f.along i q (by omega) parent
    have := (le1_window gd.2.1 (row_one gd)).mp gd _ head left (by omega)
    omega
  intro gd
  have p := (f.anc h ij).mpr (row_one gd)
  apply (le1_window (by omega) p).mpr
  intro k sub path ne
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by have := sub.le;omega : x ≤ k)
  have := path.le
  have := sub.le
  have right := (f.anc h (by omega : q ≤ j)).mp path
  have head := (f.anc (by omega : q < t) (by omega : i ≤ q)).mp sub
  have := f.weak i q (by omega) sub
  have := (le1_window gd.2.1 (row_one gd)).mp gd _ head right (by omega)
  omega

theorem join (g : Layer M y a t) : Layer M x a t := by
  refine ⟨f.before.trans g.before,g.size,?_,fun q h => (g.bot q h).trans (f.bot q h),
    fun q h => (f.mid q h).trans (g.mid q h),?_,?_⟩
  · intro q h
    have := f.depth q h
    have := g.depth q h
    omega
  · intro i j h p
    have := p.le
    have := f.weak i j h p
    have := g.weak i j h ((f.anc h (by omega)).mp p)
    omega
  intro i j h p
  have := (row_one p).le
  have := f.along i j h p
  have := g.along i j h ((f.guard h (by omega)).mp p)
  omega

theorem slice (l : s+u ≤ t) : Layer M (x+s) (y+s) u := by
  have := f.size
  have := f.before
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_⟩
  · intro q h
    rw [Nat.add_assoc,Nat.add_assoc x]
    have := f.depth (s+q) (by omega)
    have := f.depth s (by omega)
    omega
  · intro q h
    simpa only [Nat.add_assoc] using f.bot (s+q) (by omega)
  · intro q h
    simpa only [Nat.add_assoc] using f.mid (s+q) (by omega)
  · intro i j h a
    simp only [Nat.add_assoc] at a ⊢
    exact f.weak _ _ (by omega) a
  intro i j h a
  simp only [Nat.add_assoc] at a ⊢
  exact f.along _ _ (by omega) a

end Layer


#print axioms Layer.guard
#print axioms Layer.join
#print axioms Layer.slice
#print axioms HeartMatch.layer
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
