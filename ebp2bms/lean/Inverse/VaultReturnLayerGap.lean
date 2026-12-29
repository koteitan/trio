import Inverse.VaultReturnInnerStable

/-! # The first strict drop relative to each ancestor survives nested returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure LayerGap (M : Mat) (x y t : Nat) : Prop extends Layer M x y t where
  pos : 0 < t
  room : y+t < M.length
  last : entry M 0 (y+t) + entry M 0 x ≤ entry M 0 (x+t) + entry M 0 y
  drop : entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y →
    ∀ i, i < t → Anc0 M (x+i) (x+t) →
      entry M 1 (y+t) + entry M 1 (x+i) < entry M 1 (x+t) + entry M 1 (y+i) ∨
      entry M 1 (y+t) + entry M 1 (x+i) = entry M 1 (x+t) + entry M 1 (y+i) ∧
        entry M 2 (y+t) < entry M 2 (x+t)

theorem HeartGap.layer (gap : HeartGap M x y r t) (le : x ≤ y) :
    LayerGap M x y t := by
  have hd := gap.same.depth gap.pos
  simp only [Nat.add_zero] at hd
  have d := gap.drop
  rw [entry_col M (y+t)] at d
  simp only [heartCol,TRIO.collt] at d
  refine ⟨gap.same.layer le gap.size.le,gap.pos,gap.size,by omega,?_⟩
  intro eq i lt sub
  rw [gap.same.middle lt]
  by_cases g : TRIO.le1 M x (x+t)
  · have head := anc_between (row_one g) (x+i) (by omega) sub.le
    have guard := (le1_window (by have := gap.size;omega) head).mpr
      (fun _ a b e => (le1_window g.2.1 (row_one g)).mp g _ a (b.trans sub) e)
    rw [if_pos g] at d
    rw [if_pos guard]
    omega
  rw [if_neg g] at d
  omega

theorem Layer.prefix (f : Layer M x y t) (le : u ≤ t) : Layer M x y u := by
  simpa only [Nat.add_zero] using f.slice (s:=0) (u:=u) (by omega)

namespace LayerGap
variable (f : LayerGap M x y t)
include f

theorem pull (lt : i < t) (p : Anc0 M (y+i) (y+t)) : Anc0 M (x+i) (x+t) := by
  have := f.depth _ lt
  apply path_of_depth (by omega)
  intro c hc hl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  have := anc0_interval p (y+j) (by omega) (by omega)
  rcases lt_or_eq_of_le (by omega : j ≤ t) with h|rfl
  · have := f.depth _ h;omega
  have := f.last;omega

theorem carry (eq : entry M 0 (y+t) + entry M 0 x = entry M 0 (x+t) + entry M 0 y)
    (lt : i < t) (p : Anc0 M (x+i) (x+t)) : Anc0 M (y+i) (y+t) := by
  have := f.depth _ lt
  apply path_of_depth (by omega)
  intro c hc hl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ c)
  have := anc0_interval p (x+j) (by omega) (by omega)
  rcases lt_or_eq_of_le (by omega : j ≤ t) with h|rfl
  · have := f.depth _ h;omega
  omega

theorem slice (lt : s < t) : LayerGap M (x+s) (y+s) (t-s) := by
  have := f.room
  have := f.last
  have := f.depth _ lt
  refine ⟨f.toLayer.slice (by omega),by omega,by omega,?_,?_⟩ <;>
    rw [show y+s+(t-s)=y+t by omega,show x+s+(t-s)=x+t by omega]
  · omega
  intro eq i hi
  rw [Nat.add_assoc x,Nat.add_assoc y]
  exact f.drop (by omega) _ (by omega)

theorem after (g : LayerGap M y a t) : LayerGap M x a t := by
  have := f.last
  have := g.last
  refine ⟨f.toLayer.join g.toLayer,f.pos,g.room,by omega,?_⟩
  intro eq i hi p
  have := f.drop (by omega) i hi p
  have := g.drop (by omega) i hi (f.carry (by omega) hi p)
  omega

theorem extend_right (g : Layer M y a u) (lt : t < u) : LayerGap M x a t := by
  have := f.last
  have := g.size
  have := g.depth t lt
  refine ⟨f.toLayer.join (g.prefix lt.le),f.pos,by omega,by omega,?_⟩
  intro eq i hi p
  have := f.drop (by omega) i hi p
  have := g.weak _ _ lt (f.carry (by omega) hi p)
  have := g.bot t lt
  omega

theorem extend_left (g : Layer M a x u) (lt : t < u) : LayerGap M a y t := by
  have := f.last
  have := g.depth t lt
  refine ⟨(g.prefix lt.le).join f.toLayer,f.pos,f.room,by omega,?_⟩
  intro eq i hi p
  have := f.drop (by omega) i hi ((g.anc lt hi.le).mp p)
  have := g.weak _ _ lt p
  have := g.bot t lt
  omega

theorem fit (g : Fit M y a r u) (room : a+min t u < M.length) :
    LayerGap M x a (min t u) := by
  rcases lt_trichotomy t u with lt|rfl|lt
  · rw [min_eq_left lt.le]
    exact f.extend_right (g.same.layer g.before.le g.size) lt
  · rw [min_self]
    exact f.after ((g.stop.resolve_left (by omega)).layer g.before.le)
  rw [min_eq_right lt.le]
  exact ((g.stop.resolve_left (by omega)).layer g.before.le).extend_left f.toLayer lt

end LayerGap


#print axioms LayerGap.fit
#print axioms LayerGap.slice
#print axioms HeartGap.layer
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
