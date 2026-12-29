import Inverse.VaultReturnAboveStage

/-! # Exclude successor reversals for arbitrary same-index immediate copies -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem Immediate.no_above_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (eq : (valuation M).v i = (valuation M).v a) (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (f : Immediate M i a) (hi : rk true i ≤ r) (ha : rk true a < rk true i) (hr : r < rk true n) :
    ¬ AboveLoss ((valuation M).v a) (kids M i) (kids M a) := by
  intro bad
  obtain ⟨ia,al⟩ := mem_children f.child
  have sm := hi.trans_lt hr
  rcases f.compare H.std with full|⟨t,g⟩
  · have loss := bad.cut H hv h hh sm (ha.trans sm) al (by omega : i+(M.length-a) < M.length)
    rw [f.full_row H.std hv (by omega) full] at loss
    exact AboveLoss.irrefl loss
  have chain : Broad.Chain M i a t := ⟨g,H.std,.direct f g,f.synced H.std hv g.size.le g.same⟩
  have ctx : Broad.Stage M p n rk i a t 0 true := by
    refine ⟨chain,g.pos,ha.trans sm,?_,?_⟩
    · intro _ _ _ nn lt
      exact prior nn (lt.trans (ha.trans_le hi))
    intro _ _ _ win mode u hu lt
    exact lower win mode u hu (lt.trans (ha.trans_le hi))
  have := g.size
  have := g.pos
  have := H.len
  apply ctx.no_above_loss H hv h hh (fun win hu lt => sharp win hu (lt.trans (ha.trans_le hi))) f.bottom
  · exact ((prior_v_le H.std hv (by omega : i < i+t+1) (by omega : i+t+1 ≤ p) (by omega)).trans
      ((grow H h hh (by omega : i < p)).2 ((h.rank _ (by omega)).1.trans sm))).trans_eq eq
  · exact sharp chain g.pos (ha.trans_le hi) f.bottom
  exact bad.cut H hv h hh sm (ha.trans sm) al (by omega)


#print axioms Immediate.no_above_loss
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
