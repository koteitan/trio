import Inverse.VaultReturnPlainRows

/-! # Evaluation of the common part along an arbitrary actual path -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Replay (M : Mat) (x y i r t : Nat) : Prop extends Fit M x i r t where
  ge : (valuation M).v y ≤ (valuation M).v i
  rows : ∀ u, 0 < u → u ≤ t → kids (M.take (i+u)) i =
    (kids (M.take (x+u)) x).map (sh ((valuation M).v y) ((valuation M).v i))

theorem short_row (hs : standard M) (hv : Prior M) (ht : 0 < t) (hl : x+t < M.length) :
    Row (kids (M.take (x+t)) x) := by
  have st := Sibling.take (i:=x+t) hs
  exact cl_vals (consistent st.1 st.2) (hv _ hl).1.1
    (by rw [List.length_take];omega : x < (M.take (x+t)).length)

variable {P B L : List T} {w : T}

theorem Replay.move (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (v : Replay M x y i r t)
    (base : isOT ((valuation M).v y) = true)
    (hr : rk true i < rk true n) (step : Crossing M rk i k a q P w) :
    ∃ u, Replay M x y a (r+q) u ∧ u ≤ t ∧ HeartMatch M i a q u := by
  obtain ⟨b,fit⟩ := step.next.fit hs
  have := fit.before
  have := step.size
  have hi : i < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans hr)
  have joined := v.toFit.join fit
  refine ⟨_,⟨joined,v.ge.trans step.ge,?_⟩,min_le_left _ _,fun _ h' => fit.same _ (by omega)⟩
  intro u hu le
  rcases step.next with ⟨rfl,f,eq⟩|⟨rfl,f⟩
  · rw [f.plain_rows hs hv fit hu (by omega),v.rows u hu (by omega),eq]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le fit.before.le
  have ha := (h.rank _ step.size).1.trans (step.smaller.trans hr)
  rw [f.rows hs hv h ha (by decide) (fun _ h' => fit.same _ (by omega))
      (by have := fit.size;omega) hu,v.rows u hu (by omega),List.map_map]
  apply List.map_congr_left
  intro e he
  have row := short_row hs hv hu (by have := v.before;have := v.size;omega : x+u < M.length)
  exact join_sh base ot v.ge (row.1 _ he).1

theorem Chase.replay (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (g : Chain M d j t) (rise : RaisedAt M d j t s c)
    (small : rk true (j+s) < rk true n) (ch : Chase M rk (j+s) B i L) :
    ∃ r u, Replay M (d+s) (j+s) i r u ∧ u ≤ t-s := by
  have := g.before
  have := g.size
  have := rise.late
  have hl : j+s < M.length := by omega
  have base := h.sub _ hl ((h.rank _ hl).1.trans small)
  induction ch with
  | start =>
    have gap := g.heart_gap (by omega : s < t)
    have := g.offset hs
    have := (g.same s (by omega)).1
    refine ⟨0,t-s,⟨⟨by omega,by omega,gap.pos,gap.size.le,gap.same,.inr gap⟩,le_rfl,?_⟩,le_rfl⟩
    intro u hu le
    rw [rise.plain_rows g hu le]
    symm
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro e he
    exact same_sh base ((short_row hs hv hu (by omega : d+s+u < M.length)).1 _ he).1
  | move path step ih =>
    obtain ⟨r,u,v,le⟩ := ih
    obtain ⟨b,next,bound,_⟩ := v.move hs hv h base (path.rank.trans_lt small) step.toCrossing
    exact ⟨_,b,next,bound.trans le⟩


#print axioms Replay.move
#print axioms Chase.replay
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
