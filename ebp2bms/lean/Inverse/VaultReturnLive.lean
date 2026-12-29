import Inverse.VaultReturnOnlyPeak

/-! # Preserve strictness at a checkpoint before the active child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



/-- The last term is on the left path, or it has already gained strictly
at a position shared with the right side. -/
def Live (M : Mat) (d j t s c b : Nat) :=
  b = c ∨ ∃ A, CL (M.take (d+t)) (d+s) = A ++ [b] ∧
    (valuation M).o (shk d (j-d) b) < (valuation (M.take (d+t+1))).o b

def LivePeaks (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ∀ c b a, Live M d j t s c b → ¬ Peak M rk d j t s c b a

theorem LivePeaks.late (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (no : LivePeaks M p n rk) : LateCases M p n rk := by
  intro d j t s ctx sharp bad k hit
  obtain ⟨high,b,⟨A,he⟩,margin⟩ := hit.pivot H hv h hh ctx bad
  have hc : b ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have := ctx.window.before
  have := hit.later
  have rise := bad.raised H.std ctx.window
  obtain ⟨mid,hz⟩ := rise.before_high H.std bad.top hc (by omega)
  have eq := bad.last
  obtain ⟨B,b',he',gt⟩ := eq
  have eb : b' = b := by simpa using congrArg List.getLast? (he'.symm.trans he)
  subst b'
  apply no _ _ _ _ ctx sharp (d+t) b k (.inr ⟨A,he,gt⟩)
  exact ⟨rise,bad.top,bad.equal,high,by omega,by rw [shk,if_pos (by omega)];omega,
    mid,hz,margin,A,.inr ⟨he,by omega⟩,by rw [← he];exact hit.reaches⟩

theorem LivePeaks.rewrite (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : LivePeaks M p n rk) (bad : OutputFailure M d j t s)
    (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1)
    (w : LastRewrite M d j t s c b k) : False := by
  obtain ⟨a,le,high,eq,ge⟩ := w.pivot H hv h hh ctx bad
  obtain ⟨A,he⟩ := w.last
  apply no _ _ _ _ ctx sharp c b a
  · rcases lt_or_eq_of_le w.le with lt|eq
    · have hn : c ∉ CL (M.take (d+t+1)) (d+s) := by
        intro h
        rw [he] at h
        rcases List.mem_append.mp h with hc|hc
        · exact lt.not_ge ((sib_order (cl_sorted _ _) he).1 _ hc).le
        exact lt.ne' (List.mem_singleton.mp hc)
      obtain ⟨B,u,eb,_,gt⟩ := bad.unseen_gain H hv h hh ctx sharp rise hn
      have e : u = b := by
        rw [rise.fixed ctx.window hv hn] at he
        simpa using congrArg List.getLast? (eb.symm.trans he)
      subst u
      exact .inr ⟨B,eb,gt⟩
    exact .inl eq
  exact ⟨rise,hz,bad.equal,high,w.le,w.later.trans le,w.middle,w.top,
    by rw [eq];exact w.limit H hv h ctx bad,A,.inl he,by rw [← he];exact ge⟩

theorem LivePeaks.revealed (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : LivePeaks M p n rk) (bad : OutputFailure M d j t s)
    (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1) :
    Revealed M d j t s c := by
  have hn : ¬ (c ∉ CL (M.take (d+t+1)) (d+s) ∨ c ∈ CL (M.take (d+t)) (d+s)) := by
    intro cond
    obtain ⟨b,k,w⟩ := bad.fixed_rewrite H hv h hh ctx sharp rise hz cond
    exact no.rewrite H hv h hh ctx sharp bad rise hz w
  push Not at hn
  refine ⟨rise,hz,lt_of_le_of_ne rise.path.le ?_,hn.2,hn.1⟩
  intro eq
  subst c
  by_cases fresh : Fresh M d j t s
  · obtain ⟨k,hk,w,_⟩ := bad.new_counted H hv h hh ctx sharp rise hz hn.1 fresh
    have := ctx.window.before
    exact no.rewrite H hv h hh ctx sharp bad rise hz (k:=k) (b:=d+t)
      ⟨w,⟨_,cl_snoc H.std hv rise.child hn.1⟩,le_rfl,rise.rise,hz,
        by rw [shk,if_pos (by omega)];omega⟩
  exact no_overrun H hv h hh (no.late H hv h hh) ctx sharp
    (bad.overrun H hv ctx rise.child hz hn.1 rise.bottom rise.rise fresh)

theorem LivePeaks.early_hit (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : LivePeaks M p n rk) (bad : Early M d j t s q) (w : EarlyHit M d j t s q c k) : False := by
  obtain ⟨a,le,high,eq,ge⟩ := w.pivot H hv h hh ctx bad
  obtain ⟨A,he⟩ := w.last
  have old : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  have lt := bad.branch.leftward old
  obtain ⟨mid,hz⟩ := bad.branch.toRaisedAt.before_high H.std bad.branch.top old lt.le
  obtain ⟨B,b,he',gt⟩ := bad.last
  have e : b = c := by simpa using congrArg List.getLast? (he'.symm.trans he)
  subst b
  apply no _ _ _ _ ctx sharp q c a (.inr ⟨A,he,gt⟩)
  have later : shk d (j-d) c ≤ shk d (j-d) q := by
    have := (mem_children (cl_mem_children old)).1
    rw [shk,if_pos (by omega),shk,if_pos (by omega)];omega
  exact ⟨bad.branch.toRaisedAt,bad.branch.top,bad.equal,high,lt.le,later.trans (w.later.trans le),
    mid,hz,by rw [eq];exact w.limit H hv h ctx bad,A,.inr ⟨he,lt⟩,by rw [← he];exact ge⟩

theorem LivePeaks.no_early (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (no : LivePeaks M p n rk)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s))) :
    ¬ Early M d j t s q := by
  suffices ∀ r, ∀ {d j t s}, Stage M p n rk d j t s true →
      Sharp M rk (rk true (j+s)) → rk true (j+s) < r → ¬ Early M d j t s q by
    exact this _ ctx sharp (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ lt;omega
  | succ r ih =>
    intro d j t s ctx sharp hl bad
    rcases bad.descend H hv h hh ctx sharp with ⟨c,k,hit⟩|⟨k,u,hr,sub,next⟩
    · exact no.early_hit H hv h hh ctx sharp bad hit
    apply ih sub _ (by rw [Nat.add_zero];omega) next
    intro _ _ _ _ g hs ht
    exact sharp g hs (ht.trans hr)


def LiveCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → LivePeaks M p n rk

theorem complete_of_live (cases : LiveCases) : Complete := by
  apply complete_of_one
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz bad
  have no := cases M p H hv ht rk n h hh
  have v := no.revealed H hv h hh ctx sharp bad rise hz
  by_cases hf : Fresh M d j t s
  · obtain ⟨k,w⟩ := v.fresh_rewrite H hv h hh ctx sharp bad hf
    exact no.rewrite H hv h hh ctx sharp bad v.toRaisedAt v.top w
  exact no.no_early H hv h hh ctx sharp (bad.early H hv ctx v hf)

#print axioms complete_of_live
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
