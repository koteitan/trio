import Inverse.VaultReturnNoExtra

/-! # Same-level returns preserve every high child comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Immediate.full_row (hs : standard M) (hv : Prior M)
    (f : Immediate M i a) (ht : a+t = M.length) (match' : Aligned M i a t) :
    kids (M.take (i+t)) i = kids M a := by
  obtain ⟨ia,hl⟩ := mem_children f.child
  have lift := f.translated ia ht f.zero f.bottom match'
  obtain ⟨L,len,hr,hl⟩ := lift.kids (by omega : 0 < t)
  simp only [Nat.add_zero] at hr hl
  have sync := f.synced hs hv ht.le match'
  have eq : L.filter ((fun b => decide (Counted M a b)) ∘ (a + ·)) =
      L.filter ((fun b => decide (Counted (M.take (i+t)) i b)) ∘ (i + ·)) := by
    apply List.filter_congr
    intro u hu
    have hm : a+u ∈ children M a := by rw [hr];exact List.mem_map_of_mem hu
    have := (mem_children hm).1
    exact decide_eq_decide.mpr (lift.contributes (by omega : 0 < t) (len u hu) (by omega))
  unfold Divergence.kids CL
  rw [hr,hl,List.filter_map,List.filter_map,eq,List.map_map,List.map_map]
  apply List.map_congr_left
  intro u hu
  have out := (sync t le_rfl u (len u (List.mem_filter.mp hu).1)).1
  rw [ht,List.take_length] at out
  exact out

theorem HighLoss.irrefl {V : T} {L : List T} : ¬ HighLoss V L L := by
  induction L with
  | nil => intro h;cases h
  | cons x l ih =>
    intro h
    cases h with
    | greater _ lt => exact lt_irrefl _ lt
    | skip h => exact ih h

theorem Immediate.no_high_loss (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : BelowRank M rk r) (sharp : Sharp M rk r)
    (f : Immediate M i a) (hi : rk true i ≤ r) (ha : rk true a < rk true i) (hr : r < rk true n) :
    ¬ HighLoss ((valuation M).v a) (kids M i) (kids M a) := by
  intro bad
  obtain ⟨ia,al⟩ := mem_children f.child
  have sm := hi.trans_lt hr
  rcases f.compare H.std with full|⟨t,g⟩
  · have loss := bad.cut H hv h hh sm (ha.trans sm) al (by omega : i+(M.length-a) < M.length)
    rw [f.full_row H.std hv (by omega) full] at loss
    exact HighLoss.irrefl loss
  have chain : Chain M i a t := ⟨g,H.std,.direct f g,f.synced H.std hv g.size.le g.same⟩
  have ctx : Stage M p n rk i a t 0 true := by
    refine ⟨chain,g.pos,ha.trans sm,?_,?_⟩
    · intro _ _ _ nn lt
      exact prior nn (lt.trans (ha.trans_le hi))
    intro _ _ _ win mode u hu lt
    exact lower win mode u hu (lt.trans (ha.trans_le hi))
  apply ctx.no_high_loss H hv h hh (fun win hu lt => sharp win hu (lt.trans (ha.trans_le hi))) f.bottom
  exact bad.cut H hv h hh sm (ha.trans sm) al (by have := g.size;omega)

def RaisedShieldCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ r, r < rk true n → Before M p rk r → BelowRank M rk r → Sharp M rk r →
  ∀ i k a P y, rk true i ≤ r → Crossing M rk i k a 1 P y → Heart M i a 1 →
    ¬ HighLoss ((valuation M).v a) (kids M i) (kids M a)

theorem complete_of_raised_shield (cases : RaisedShieldCases) : Complete := by
  apply complete_of_shield
  intro M p H hv ht rk n h hh r hr prior lower sharp i k a q P y hi c
  by_contra bad
  have loss := c.loss bad
  rcases c.next with ⟨_,f,_⟩|⟨rfl,f⟩
  · exact f.no_high_loss H hv h hh prior lower sharp (Nat.le_of_lt_succ hi) c.smaller hr loss
  exact cases M p H hv ht rk n h hh r hr prior lower sharp i k a P y (Nat.le_of_lt_succ hi) c f loss


#print axioms Immediate.no_high_loss
#print axioms complete_of_raised_shield
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
