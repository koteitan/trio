import Inverse.VaultReturnChase

/-! # The last reversal on an actual path must be a raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P B : List T} {y : T}

structure LastRise (M : Mat) (rk : Bool → Nat → Nat) (j : Nat) (B : List T)
    (i k a : Nat) (L P : List T) (y : T) : Prop extends Visit M rk i k a 1 L P y where
  path : Chase M rk j B i L
  heart : Heart M i a 1
  lost : ¬ Outrun (P ++ [y]) (kids M a)

theorem Chase.rank (ch : Chase M rk j B i L) : rk true i ≤ rk true j := by
  induction ch with
  | start => exact le_rfl
  | move _ step ih => exact step.smaller.le.trans ih

theorem Chase.sublist (ch : Chase M rk j B i L) : ∃ R, B = L ++ R := by
  induction ch with
  | start => exact ⟨[],by simp⟩
  | move _ step ih =>
    obtain ⟨R,he⟩ := ih
    obtain ⟨S,eq⟩ := step.part
    exact ⟨S ++ R,by rw [he,eq,List.append_assoc]⟩

theorem Chase.last_rise (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true j)) (lower : BelowRank M rk (rk true j))
    (sharp : Sharp M rk (rk true j)) (small : rk true j < rk true n)
    (hl : j < M.length) (hz : entry M 2 j = 0)
    (row : Row B) (tall : ∀ e ∈ B, Tall ((valuation M).v j) e)
    (win : Outrun B (kids M j)) (hit : spArg ((valuation M).v j) z (sumN B) ≤ argAt M j) :
    ∃ i k a L P y, LastRise M rk j B i k a L P y := by
  suffices ∀ m, ∀ i L, Chase M rk j B i L → rk true i < m → i < M.length → entry M 2 i = 0 →
      Row L → (∀ e ∈ L, Tall ((valuation M).v i) e) → Outrun L (kids M i) →
      spArg ((valuation M).v i) z (sumN L) ≤ argAt M i →
      ∃ i k a L P y, LastRise M rk j B i k a L P y from
    this _ j B .start (Nat.lt_succ_self _) hl hz row tall win hit
  intro m
  induction m with
  | zero => intro _ _ _ h';omega
  | succ m ih =>
    intro i L ch lt hi hz row tall win hit
    have prev : Before M p rk (rk true i) := fun nn h' => prior nn (h'.trans_le ch.rank)
    obtain ⟨k,a,q,P,y,visit⟩ :=
      next_visit H h hh prev (ch.rank.trans_lt small) hi hz row tall win hit
    by_cases pass : Outrun (P ++ [y]) (kids M a)
    · exact ih a _ (.move ch visit) (by have := visit.smaller;omega) visit.size visit.next.bottom
        visit.sorted (fun _ he => (visit.tall _ he).2) pass visit.reach
    rcases visit.next with ⟨_,f,_⟩|⟨rfl,f⟩
    · exact (f.no_high_loss H hv h hh prior lower sharp ch.rank visit.smaller small
        (visit.loss pass)).elim
    exact ⟨i,k,a,L,P,y,visit,ch,f,pass⟩

def LastRiseCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P y, ¬ LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P y

theorem complete_of_last_rise (cases : LastRiseCases) : Complete := by
  apply complete_of_one
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz bad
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
  have hit : spArg ((valuation M).v (j+s)) z (sumN (kids (M.take (d+t+1)) (d+s))) ≤
      argAt M (j+s) := by
    by_contra! lt
    rw [bad.equal] at lt
    have strict : (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) := by
      rw [(output h hh hr ctx.small).1,o_cl_eq cons good hl]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨bad.equal,lt⟩)
    exact bad.failure ⟨strict.le,fun _ _ => strict⟩
  obtain ⟨i,k,a,L,P,y,v⟩ := Chase.last_rise H hv h hh ctx.prior ctx.lower sharp ctx.small hr
    rise.bottom row tall (bad.outrun H hv h hh ctx sharp rise hz) hit
  exact cases M p H hv ht rk n h hh _ _ _ _ ctx sharp c rise hz bad.equal i k a L P y v


#print axioms Chase.last_rise
#print axioms complete_of_last_rise
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
