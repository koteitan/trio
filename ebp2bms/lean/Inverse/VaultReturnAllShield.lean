import Inverse.VaultReturnOutrunFresh

/-! # From a local comparison inside one matrix to the global inverse theorem -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem OutputFailure.outrun (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) (rise : RaisedAt M d j t s c)
    (hz : entry M 2 c = 1) : Outrun (kids (M.take (d+t+1)) (d+s)) (kids M (j+s)) := by
  by_cases counted : c ∈ CL (M.take (d+t+1)) (d+s)
  · by_cases old : c ∈ CL (M.take (d+t)) (d+s)
    · obtain ⟨A,he⟩ := last_on_path old rise.path
      exact outrun_old H hv ctx he (ctx.strict_slot H hv h hh sharp he rise.path).1
    rcases lt_or_eq_of_le rise.path.le with lt|eq
    · have v : Revealed M d j t s c := ⟨rise,hz,lt,old,counted⟩
      by_cases hf : Fresh M d j t s
      · exact v.outrun H hv h hh ctx sharp bad hf
      obtain ⟨A,b,he,gt⟩ := (bad.early H hv ctx v hf).last
      exact outrun_old H hv ctx he gt
    subst c
    by_cases hf : Fresh M d j t s
    · exact bad.outrun_new H hv h hh ctx rise hz counted hf
    obtain ⟨A,b,he,gt⟩ := (bad.overrun H hv ctx rise.child hz counted rise.bottom rise.rise hf).last
    exact outrun_old H hv ctx he gt
  obtain ⟨A,b,he,_,gt⟩ := bad.unseen_gain H hv h hh ctx sharp rise counted
  exact outrun_old H hv ctx he gt

def ShieldCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ r, r < rk true n → Before M p rk r → BelowRank M rk r → Sharp M rk r →
    Shield M rk (r+1)

theorem complete_of_shield (cases : ShieldCases) : Complete := by
  apply complete_of_one
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz bad
  have safe : Shield M rk (rk true (j+s)+1) := cases M p H hv ht rk n h hh _ ctx.small ctx.prior ctx.lower sharp
  have := ctx.window.before
  have := ctx.window.size
  have := ctx.within
  have hl : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hr : j+s < M.length := by omega
  have hs := Sibling.take (i:=d+t+1) H.std
  have cons := consistent hs.1 hs.2
  have good := (hv _ (by omega : d+t+1 < M.length)).1.1
  have row : Row (kids (M.take (d+t+1)) (d+s)) := cl_vals cons good hl
  have tall := rise.all_tall ctx.window hv hz
  rw [← bad.equal] at tall
  have bound := safe.protect H h hh ctx.prior ctx.small (Nat.lt_succ_self _) hr rise.bottom
    row tall (bad.outrun H hv h hh ctx sharp rise hz)
  rw [bad.equal] at bound
  have lt : (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) := by
    rw [(output h hh hr ctx.small).1,o_cl_eq cons good hl]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨bad.equal,bound⟩)
  exact bad.failure ⟨lt.le,fun _ _ => lt⟩


#print axioms OutputFailure.outrun
#print axioms complete_of_shield
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
