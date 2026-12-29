import Inverse.VaultReturnBranchStep

/-! # Transport across the whole path before the final rise -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U W : T}
theorem BranchStep.join (hv : Prior M)
    (f : BranchStep M x i t V U) (g : BranchStep M i a t U W)
    (before : x < i) (size : i+t ≤ M.length)
    (same : HeartMatch M x i r t) (v : isOT V = true) (u : isOT U = true) (le : V ≤ U) :
    BranchStep M x a t V W := by
  obtain ⟨_,d,rfl,f⟩ := f
  obtain ⟨base,j,rfl,g⟩ := g
  refine ⟨base,d+j,by omega,f.compose g (hv _ (by omega)).1.1 v u le ?_⟩
  intro m hm hl
  rw [List.length_take] at hl
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  rw [take_guard (by omega) (by omega),take_guard size (by omega),show x+b+d = x+d+b by omega]
  exact same.guarded (by omega) (by omega) (by omega)

variable {B L : List T}

theorem Chase.branchStep (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (g : Chain M d j t) (rise : RaisedAt M d j t s c)
    (small : rk true (j+s) < rk true n) (ch : Chase M rk (j+s) B i L)
    (match' : HeartMatch M (d+s) i r u) (hl : i+u ≤ M.length) (hu : 1 < u)
    (root : (valuation (M.take (d+s+u))).v (d+s) = (valuation M).v (j+s)) :
    BranchStep M (d+s) i u ((valuation M).v (j+s)) ((valuation M).v i) := by
  have := g.before
  have := g.size
  have hs' := rise.late
  have hy : j+s < M.length := by omega
  have base := h.sub _ hy ((h.rank _ hy).1.trans small)
  induction ch generalizing r with
  | start =>
    have gap := g.heart_gap (by omega : s < t)
    have := g.offset hs
    have := (g.same s (by omega)).1
    have fit : Fit M (d+s) (j+s) 0 (t-s) :=
      ⟨by omega,by omega,gap.pos,gap.size.le,gap.same,.inr gap⟩
    have := fit.maximal match' hl
    have e := g.same s (by omega)
    apply plain_step hs hv (by omega) (by omega) hl (e.2.2.trans rise.bottom) rise.bottom _ _ _ root
    · intro a ha
      have he := g.same (s+a) (by omega)
      simp only [← Nat.add_assoc] at he
      exact ⟨by have := he.1;have := e.1;omega,he.2⟩
    · exact fun x hx hx' => anc0_interval ((anc0_of_child rise.child).trans rise.path) x hx (by omega)
    intro a ha
    simpa only [Nat.add_assoc] using g.sync (s+u) (by omega) (s+a) (by omega)
  | @move i k a q D P w path step ih =>
    obtain ⟨r',t',v,_⟩ := path.replay hs hv h g rise small
    obtain ⟨b,f⟩ := step.next.fit hs
    have := (v.toFit.join f).maximal match' hl
    have := v.before
    have := f.before
    have eq := ih (r:=r') (fun _ h' => v.same _ (by omega)) (by omega)
    have hi : i < M.length := by omega
    have sm := path.rank.trans_lt small
    have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
    refine eq.join hv ?_ v.before (by omega) (r:=r') (fun _ h' => v.same _ (by omega)) base ot v.ge
    rcases step.next with ⟨rfl,z',ev⟩|⟨rfl,z'⟩
    · have same : Aligned M i a u := fun _ h' => (plain_match f.depth).mp f.same _ (by omega)
      rw [ev]
      exact plain_step hs hv f.before (by omega) hl z'.zero z'.bottom same (z'.deep_left f.before same)
        (z'.synced hs hv hl same u le_rfl) eq.1
    obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le f.before.le
    exact z'.branchStep hs hv h ((h.rank _ step.size).1.trans (step.smaller.trans sm))
      (by decide) (fun _ h' => f.same _ (by omega)) hl hu


#print axioms Chase.branchStep
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
