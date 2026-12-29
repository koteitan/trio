import Inverse.VaultReturnLatePivot

/-! # Global reduction to a raised return or a previously hidden child becoming counted -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



/-- The two possible left arguments use the new evaluation in both cases. -/
def checkpoint (M : Mat) (x u : Nat) (A : List Nat) :=
  t2B ((valuation (M.take (u+1))).v x) (valuation (M.take (u+1))) A

structure Peak (M : Mat) (rk : Bool → Nat → Nat) (d j t s c b a : Nat) : Prop where
  branch : RaisedAt M d j t s c
  top : entry M 2 c = 1
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  high : HighReturn M rk (j+s) a
  prior : b ≤ c
  later : shk d (j-d) b ≤ a
  middle : entry M 1 b = entry M 1 (d+s)+1
  bottom : entry M 2 b = 1
  margin : add ((valuation M).v a) (omega one) ≤ (valuation (M.take (d+t+1))).v b
  reaches : ∃ A, (CL (M.take (d+t+1)) (d+s) = A ++ [b] ∨
      CL (M.take (d+t)) (d+s) = A ++ [b] ∧ b < c) ∧
      checkpoint M (d+s) (d+t) (A ++ [b]) ≤ argAt M a

def Peaks (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ∀ c b a, ¬ Peak M rk d j t s c b a

theorem Peaks.late (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (no : Peaks M p n rk) : LateCases M p n rk := by
  intro d j t s ctx sharp bad k hit
  obtain ⟨high,b,⟨A,he⟩,margin⟩ := hit.pivot H hv h hh ctx bad
  have hc : b ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have := ctx.window.before
  have := hit.later
  have rise := bad.raised H.std ctx.window
  obtain ⟨mid,hz⟩ := rise.before_high H.std bad.top hc (by omega)
  apply no _ _ _ _ ctx sharp (d+t) b k
  exact ⟨rise,bad.top,bad.equal,high,by omega,by rw [shk,if_pos (by omega)];omega,
    mid,hz,margin,A,.inr ⟨he,by omega⟩,by rw [← he];exact hit.reaches⟩

theorem Peaks.rewrite (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : Peaks M p n rk) (bad : OutputFailure M d j t s)
    (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1)
    (w : LastRewrite M d j t s c b k) : False := by
  obtain ⟨a,le,high,eq,ge⟩ := w.pivot H hv h hh ctx bad
  obtain ⟨A,he⟩ := w.last
  apply no _ _ _ _ ctx sharp c b a
  exact ⟨rise,hz,bad.equal,high,w.le,w.later.trans le,w.middle,w.top,
    by rw [eq];exact w.limit H hv h ctx bad,A,.inl he,by rw [← he];exact ge⟩

structure Revealed (M : Mat) (d j t s c : Nat) : Prop extends RaisedAt M d j t s c where
  top : entry M 2 c = 1
  old : c < d+t
  hidden : c ∉ CL (M.take (d+t)) (d+s)
  appears : c ∈ CL (M.take (d+t+1)) (d+s)

theorem Peaks.revealed (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (no : Peaks M p n rk) (bad : OutputFailure M d j t s)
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

def TwoTargets := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  Peaks M p n rk ∧
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ∀ c, Revealed M d j t s c → ¬ OutputFailure M d j t s

theorem complete_of_two_targets (cases : TwoTargets) : Complete := by
  apply complete_of_one
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz bad
  obtain ⟨no,stop⟩ := cases M p H hv ht rk n h hh
  exact stop _ _ _ _ ctx sharp c (no.revealed H hv h hh ctx sharp bad rise hz) bad

#print axioms Peaks.revealed
#print axioms complete_of_two_targets
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
