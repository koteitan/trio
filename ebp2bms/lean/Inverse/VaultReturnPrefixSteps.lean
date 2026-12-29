import Inverse.VaultReturnLocalStep

/-! # Retain all smaller comparisons in the induction on matrix length -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def Safe (M : Mat) (p : Nat) :=
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
    Before M p rk (rk true n) ∧ Broad.BelowRank M rk (rk true n) ∧ Broad.Sharp M rk (rk true n)

def PriorSafe (M : Mat) :=
  ∀ p, p+1 < M.length → Safe (M.take (p+1)) p

theorem Broad.OutputStep.bounds (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (step : Broad.OutputStep M p n rk) :
    Before M p rk (rk true n) ∧ Broad.BelowRank M rk (rk true n) ∧ Broad.Sharp M rk (rk true n) := by
  have test := step.joint H hv h hh
  have no : NoReversal M p n rk := by
    intro d j t s
    exact ⟨fun ctx => (test d j t s).1 (Broad.Trial.stage H hv h hh test ctx),
      fun ctx => (test d j t s).2 (Broad.Trial.stage H hv h hh test ctx)⟩
  have prev : Before M p rk (rk true n) := Cut.before H hv ht h hh (no.tests H hv)
  have lower : Broad.BelowRank M rk (rk true n) := Broad.Joint.induction H hv h hh test prev le_rfl
  refine ⟨prev,lower,?_⟩
  intro d j t s win hu sm
  have ctx : Broad.Stage M p n rk d j t s true := by
    refine ⟨win,hu,sm,fun nn lt => prev nn (lt.trans sm),?_⟩
    intro _ _ _ g mode a ha lt
    exact lower g mode a ha (lt.trans sm)
  exact (step _ _ _ _ ctx (Broad.OutputStep.sharp step ctx)).2

theorem Safe.twins (H : Data M p) (v : Valid M) (ok : Safe M p) :
    Twins M (valuation M) := by
  intro i d j hd hj hdj hnext he ha hb
  obtain ⟨r,hr⟩ := rk_std H.std.1 H.std.2
  have hl := (mem_children hj).2
  have h : Ready M (valuation M) r j := ⟨consistent H.std.1 H.std.2,hr,hl,
    fun e hx _ => v.1.1.ot_v e hx,fun e hx _ => v.1.1.ot_o e hx⟩
  have hh : Earlier M (valuation M) r j := fun e _ _ => (v.2 e).1
  have b := (ok r j h hh).1 (i:=i) (d:=d) (j:=j) ⟨hd,hj,hdj,hnext,he,ha,hb⟩ (hr _ hl).1
  have := H.len
  exact b.trans ((Truncation.erase H.std H.len v.1.1 H.pre.ot_o).2 d (by omega)).2

theorem prior_data (hs : standard M) (hv : Prior M) (lt : p+1 < M.length) :
    Data (M.take (p+1)) p := by
  refine ⟨Sibling.take hs,by rw [List.length_take];omega,?_⟩
  rw [List.take_take,min_eq_left (by omega)]
  exact (hv _ (by omega : p < M.length)).1.1

def PrefixRising := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → RisingStep M p n rk

theorem PrefixRising.prior_safe (solve : PrefixRising) (hs : standard M) (hv : Prior M) : PriorSafe M := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro lt
    have H := prior_data hs hv lt
    have valid := prior_part hv (p+1)
    have prev : PriorSafe (M.take (p+1)) := by
      intro q l
      rw [List.length_take] at l
      rw [List.take_take,min_eq_left (by omega)]
      exact ih q (by omega) (by omega)
    have ht : Twins ((M.take (p+1)).take p) (valuation ((M.take (p+1)).take p)) := by
      rw [List.take_take,min_eq_left (by omega)]
      cases p with
      | zero =>
        intro i d j hd
        have := (mem_children hd).2
        simp at this
      | succ q => exact (ih q (by omega) (by omega)).twins (prior_data hs hv (by omega)) (hv _ (by omega))
    intro rk n h hh
    exact (solve _ _ H valid ht prev rk n h hh).step H valid ht h hh |>.bounds H valid ht h hh

theorem complete_of_prefix_rising (solve : PrefixRising) : Complete := by
  apply Broad.complete_of_output
  intro M p H hv ht rk n h hh
  exact (solve _ _ H hv ht (solve.prior_safe H.std hv) rk n h hh).step H hv ht h hh


#print axioms Broad.OutputStep.bounds
#print axioms PrefixRising.prior_safe
#print axioms complete_of_prefix_rising
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
