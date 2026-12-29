import Inverse.VaultReturnHeartIndex

/-! # Transport of a guarded subscript along every step of the descent -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Fit.maximal (f : Fit M x i r t) (g : HeartMatch M x i q u) (hl : i+u ≤ M.length) :
    u ≤ t := by
  by_contra! lt
  have := f.pos
  have := f.before
  have e := f.same.middle f.pos
  have e' := g.middle (by omega : 0 < u)
  simp only [Nat.add_zero,if_pos (le1_self (by omega : x < M.length))] at e e'
  obtain rfl : q = r := by omega
  have drop := (f.stop.resolve_left (by omega)).drop
  rw [g _ lt] at drop
  simp [TRIO.collt] at drop

variable {B L : List T}

theorem Chase.index (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (g : Chain M d j t) (rise : RaisedAt M d j t s c)
    (small : rk true (j+s) < rk true n) (ch : Chase M rk (j+s) B i L)
    (match' : HeartMatch M (d+s) i r u) (hl : i+u ≤ M.length) (hu : 1 < u)
    (hm : m < u) (guard : TRIO.le1 M (d+s) (d+s+m))
    (le : (valuation M).v (j+s) ≤ (valuation (M.take (d+s+u))).v (d+s+m)) :
    (valuation (M.take (i+u))).v (i+m) =
      shf ((valuation M).v (j+s)) ((valuation M).v i)
        ((valuation (M.take (d+s+u))).v (d+s+m)) := by
  have := g.before
  have := g.size
  have hs' := rise.late
  have hy : j+s < M.length := by omega
  have base := h.sub _ hy ((h.rank _ hy).1.trans small)
  have sub (l : d+s+u < M.length) := (hv _ l).1.1.ot_v (d+s+m) (by rw [List.length_take];omega)
  induction ch generalizing r with
  | start =>
    have gap := g.heart_gap (by omega : s < t)
    have := g.offset hs
    have := (g.same s (by omega)).1
    have fit : Fit M (d+s) (j+s) 0 (t-s) :=
      ⟨by omega,by omega,gap.pos,gap.size.le,gap.same,.inr gap⟩
    have := fit.maximal match' hl
    rw [same_shf base (sub (by omega)) le]
    simpa only [Nat.add_assoc] using (g.sync (s+u) (by omega) (s+m) (by omega)).2.symm
  | @move i k a q D P w path step ih =>
    obtain ⟨r',t',v,_⟩ := path.replay hs hv h g rise small
    obtain ⟨b,f⟩ := step.next.fit hs
    have := (v.toFit.join f).maximal match' hl
    have := v.before
    have := f.before
    have eq := ih (r:=r') (fun _ h' => v.same _ (by omega)) (by omega)
    rcases step.next with ⟨rfl,z',ev⟩|⟨rfl,z'⟩
    · have same : Aligned M i a u := fun _ h' => (plain_match f.depth).mp f.same _ (by omega)
      rw [← (z'.synced hs hv hl same u le_rfl m hm).2,eq,ev]
    have hi : i < M.length := by omega
    have sm := path.rank.trans_lt small
    have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
    have ha := (h.rank _ step.size).1.trans (step.smaller.trans sm)
    have gd := (v.same.guarded (by omega : m < t') (by omega) (by omega)).mp guard
    obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le f.before.le
    rw [z'.index hs hv h ha (by decide) (fun _ h' => f.same _ (by omega)) hl hu hm gd,
      eq,join_shf base ot v.ge (sub (by omega))]


#print axioms Chase.index
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
