import Inverse.VaultReturnSpanExternal

/-! # Transport upgrade targets even when the middle shift ends within the branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def Traceable (M : Mat) (d j t : Nat) :=
  ∀ {x y b}, x+1 = d+t → y+1 = j+t →
    Candidate M y b (entry M 0 (x+1) + (entry M 0 j - entry M 0 d)) →
    (valuation (M.take (d+t+1))).v x = (valuation M).v b ∧
      topped (M.take (j+t)) b ≠ true

theorem Chain.traceable (g : Chain M d j t) (hv : Prior M) : Traceable M d j t :=
  fun hx hy h => g.route.target g.std hv hx hy h

theorem Candidate.enlarge (f : Candidate M y b q) (le : q ≤ r) :
    Candidate M y b r := ⟨f.mid,f.zero,f.shape,f.above,f.earlier,f.depth.trans_le le⟩

theorem Chain.prefix_trace (hv : Prior M) (g : Chain M d j t)
    (len : s+u ≤ t) (pos : k+1 = u)
    (path : Anc0 M (d+s) (d+s+u))
    (cand : Candidate M (j+s+k) b (entry M 0 (j+s)+1)) :
    (valuation (M.take (d+s+u+1))).v (d+s+k) = (valuation M).v b ∧
      topped (M.take (j+s+u)) b ≠ true := by
  have := g.before
  have := g.size
  have := g.offset g.std
  have := (g.same s (by omega)).1
  have := anc0_e0_lt path (by omega)
  rcases len.lt_or_eq with lt|eq
  · have depth := (g.same (s+u) lt).1
    have he : j+s+k+1 = j+s+u := by omega
    have c := cand.enlarge (show entry M 0 (j+s)+1 ≤ entry M 0 (j+s+k+1) by
      rw [he]
      rw [← Nat.add_assoc,← Nat.add_assoc] at depth
      omega)
    obtain ⟨val,op⟩ := c.realize g.std hv (by omega)
    rw [he] at val op
    have sync := (g.sync (s+u+1) (by omega) (s+k) (by omega)).2
    simp only [← Nat.add_assoc] at sync
    exact ⟨sync.trans val,op⟩
  have c := cand.enlarge
    (show entry M 0 (j+s)+1 ≤ entry M 0 (d+s+k+1) + (entry M 0 j - entry M 0 d) by
      rw [show d+s+k+1 = d+s+u by omega];omega)
  rw [Nat.add_assoc d,Nat.add_assoc j,eq]
  exact g.traceable hv (by omega) (by omega) c

variable {B L : List T} {V U : T} {l : Nat}

theorem LowSpan.traceable (hv : Prior M) (g : Chain M d j t)
    (ch : Chase M rk (j+s) B a L)
    (br : HighBranch M (d+s) (d+t)) (zero : entry M 2 (j+s) = 0) (bot : entry M 2 a = 0)
    (len : s+u ≤ t) (gap : HeartGap M (d+s) a r u)
    (map : BranchMap (M.take (d+s+u)) (M.take (a+u)) (d+s) (a-(d+s)) V U)
    (f : LowSpan M rk (d+s) b a u l) :
    Traceable M (d+s+l) (a+l) (u-l) := by
  intro x y c hx hy cand
  have := g.before
  have := f.late
  have := f.old
  have := gap.size
  have road := ch.road.1.le
  let k := u-1
  have ku : k+1 = u := by unfold k;omega
  obtain rfl : x = d+s+k := by omega
  obtain rfl : y = a+k := by omega
  rw [show d+s+l+(u-l) = d+s+u by omega,show a+l+(u-l) = a+u by omega]
  rw [show d+s+k+1 = d+s+u by omega,show entry M 0 (a+l) - entry M 0 (d+s+l) =
    entry M 0 a - entry M 0 (d+s) by rw [gap.same.depth f.old];omega] at cand
  have ng := unguarded (by omega : d+s < d+s+l) f.low (f.paths gap (by omega) (by omega : k < u)).1
  have low := mt (gap.same.guarded (by omega : k < u) (by omega) (by omega)).mpr ng
  have path := anc_between br.path (d+s+u) (by omega) (by omega)
  have pa := anc_between br.path (d+s+k) (by omega) (by omega)
  by_cases ac : a ≤ c
  · exact gap.same.internal_target g.std hv (by omega) gap.size map ku
      ((gap.same.ancestor (by omega) (Nat.zero_le _) (gap.same.depth (by omega : k < u))).mp pa)
      bot low ac cand
  have base : HeartMatch M (d+s) (j+s) 0 u := fun _ h' =>
    (g.heart_gap (by omega : s < t)).same _ (by omega)
  obtain ⟨lt,hc⟩ := ch.external_candidate g.std base gap.same (by omega) gap.size ku pa zero low
    (by omega) cand
  obtain ⟨val,op⟩ := g.prefix_trace hv len ku path hc
  exact ⟨val,still_open g.std (by omega) (by omega) op⟩


#print axioms Chain.prefix_trace
#print axioms LowSpan.traceable
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
