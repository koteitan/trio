import Inverse.VaultReturnHeartGuard

/-! # Compose first differences with further raises of the middle row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical

theorem HeartMatch.column (g : HeartMatch M i j r t)
    (e : entry M 0 i ≤ entry M 0 j) (e' : entry M 0 j ≤ entry M 0 k)
    (hu : u < t) (hl : i+u < M.length) (hr : j+u < M.length) (q : Nat) :
    heartCol M j k q u = heartCol M i k (r+q) u := by
  have hz := e2_of_col (g u hu)
  change entry M 2 (j+u) = entry M 2 (i+u) at hz
  rw [heartCol,heartCol,g.depth hu,g.middle hu,hz,← g.guarded hu hl hr]
  split <;> simp only [Prod.mk.injEq,and_true] <;> omega

theorem HeartMatch.join (g : HeartMatch M i j r t) (next : HeartMatch M j k q u)
    (e : entry M 0 i ≤ entry M 0 j) (e' : entry M 0 j ≤ entry M 0 k)
    (hu : u ≤ t) (hl : i+u ≤ M.length) (hr : j+u ≤ M.length) :
    HeartMatch M i k (r+q) u := by
  intro a ha
  rw [next _ ha,g.column e e' (by omega) (by omega) (by omega)]

theorem HeartGap.shift_end (g : HeartGap M i j r t)
    (e : entry M 0 i ≤ entry M 0 j) (e' : entry M 0 j ≤ entry M 0 k)
    (hl : i+t < M.length) (q : Nat) :
    TRIO.collt (heartCol M j k q t) (heartCol M i k (r+q) t) := by
  have hd := g.drop
  rw [entry_col M (j+t)] at hd
  simp only [TRIO.collt,heartCol] at hd ⊢
  by_cases eq : entry M 0 (j+t) = entry M 0 (i+t) + (entry M 0 j - entry M 0 i)
  case neg => omega
  have le : entry M 1 (j+t) ≤ entry M 1 (i+t)+r := by split at hd <;> omega
  have hg := g.same.pull g.pos le_rfl hl eq le
  by_cases hy : TRIO.le1 M j (j+t)
  · rw [if_pos hy,if_pos (hg hy)]
    rw [if_pos (hg hy)] at hd
    omega
  rw [if_neg hy]
  split_ifs at hd ⊢ <;> omega

theorem HeartGap.join (g : HeartGap M i j r t) (next : HeartMatch M j k q u)
    (e : entry M 0 i ≤ entry M 0 j) (e' : entry M 0 j ≤ entry M 0 k)
    (hl : i+t < M.length) (pos : 0 < u) (size : k+u < M.length)
    (len : u ≤ t) (drop : TRIO.collt (col M (k+u)) (heartCol M j k q u) ∨
      col M (k+u) = heartCol M j k q u)
    (last : u = t ∨ TRIO.collt (col M (k+u)) (heartCol M j k q u)) :
    HeartGap M i k (r+q) u := by
  have := g.size
  refine ⟨pos,size,g.same.join next e e' len (by omega) (by omega),?_⟩
  rcases lt_or_eq_of_le len with lt|eq
  · rw [← g.same.column e e' lt (by omega) (by omega)]
    exact last.resolve_left lt.ne
  subst u
  have h := g.shift_end e e' hl q
  rcases drop with hd|he
  · unfold TRIO.collt at hd h ⊢
    omega
  rwa [he]

theorem Chain.heart_gap (g : Chain M d j t) (hs : s < t) :
    HeartGap M (d+s) (j+s) 0 (t-s) := by
  have := g.offset g.std
  have := (g.same s hs).1
  have := g.size
  have add : s+(t-s) = t := by omega
  refine ⟨by omega,by omega,?_,?_⟩
  · intro u hu
    obtain ⟨h₀,h₁,h₂⟩ := g.same (s+u) (by omega)
    simp only [← Nat.add_assoc] at h₀ h₁ h₂
    rw [col_eq_entries,heartCol]
    simp only [ite_self,Nat.add_zero,Prod.mk.injEq]
    omega
  have old := g.drop
  rw [entry_col M (j+t)] at old
  rw [heartCol,Nat.add_assoc d,Nat.add_assoc j,add,entry_col M (j+t)]
  simp only [ite_self,Nat.add_zero,TRIO.collt] at old ⊢
  omega

#print axioms HeartGap.join
#print axioms Chain.heart_gap
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
