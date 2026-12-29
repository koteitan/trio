import Inverse.VaultReturnHeartJoin

/-! # A raised return from a live peak matches at least the first child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Joined (M : Mat) (i j k r q t u : Nat) : Prop where
  len : u ≤ t
  size : k+u ≤ M.length
  matched : HeartMatch M j k q u
  whole : HeartMatch M i k (r+q) u
  finish : k+u = M.length ∨ HeartGap M i k (r+q) u

theorem HeartGap.advance (hs : standard M) (g : HeartGap M i j r t)
    (hij : i < j) (e : entry M 0 i ≤ entry M 0 j)
    (next : Heart M j k q) :
    ∃ u, Joined M i j k r q t u := by
  have := g.pos
  have := g.size
  have hjk := next.before
  have hl := next.guard.2.1
  have e' := (anc0_e0_lt next.path hjk.ne).le
  have stop (len : k+t < M.length) (h : HeartMatch M j k q t) :
      ∃ u, Joined M i j k r q t u := by
    have hd := next.raw_return hs hjk g.pos len h
    have gap := g.join h e e' (by omega) g.pos len le_rfl hd (.inl rfl)
    exact ⟨t,le_rfl,len.le,h,gap.same,.inr gap⟩
  rcases next.compare hs with full|⟨u,cut⟩
  · by_cases len : k+t < M.length
    · exact stop len (fun _ h => full _ (by omega))
    have le : M.length-k ≤ t := by omega
    exact ⟨M.length-k,le,by omega,full,g.same.join full e e' le (by omega) (by omega),.inl (by omega)⟩
  have := cut.size
  rcases le_or_gt u t with le|lt
  · have gap := g.join cut.same e e' (by omega) cut.pos cut.size le (.inl cut.drop) (.inr cut.drop)
    exact ⟨u,le,cut.size.le,cut.same,gap.same,.inr gap⟩
  exact stop (by omega) (fun _ h => cut.same _ (by omega))

theorem Peak.advance (g : Chain M d j t)
    (pk : Peak M rk d j t s c b a) :
    ∃ u, 1 < u ∧ Joined M (d+s) (j+s) a 0 1 (t-s) u := by
  have := g.before
  have := g.size
  have := g.offset g.std
  have := pk.branch.late
  have := (g.same s (by omega)).1
  have heart := pk.high.heart g.std pk.branch.bottom
  obtain ⟨u,next⟩ := (g.heart_gap (by omega : s < t)).advance g.std (by omega) (by omega) heart
  refine ⟨u,?_,next⟩
  rcases next.finish with eq|gap
  · have := (mem_children pk.high.first).2
    omega
  by_contra! hn
  obtain rfl : u = 1 := by have := gap.pos;omega
  have X := (sInvXJ_std g.std.1 g.std.2).1
  have hl := first_child pk.branch.child
  have := X.r0p _ _ (mem_children_iff.mp hl).2
  have := X.r1s _ _ (mem_children_iff.mp hl).2
  have := X.z2 (d+s+1)
  have := X.r0p _ _ (mem_children_iff.mp pk.high.first).2
  have := pk.high.high
  have := pk.high.top
  have := heart.mid
  have := anc0_e0_lt heart.path heart.before.ne
  have := (g.same s (by omega)).2.1
  have drop := gap.drop
  rw [entry_col M (a+1)] at drop
  simp only [heartCol,TRIO.collt] at drop
  split at drop <;> omega

#print axioms HeartGap.advance
#print axioms Peak.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
