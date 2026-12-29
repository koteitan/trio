import Inverse.VaultReturnLiveProtection

/-! # Control the next index from the corresponding middle ancestors -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


/-- A segment with no new middle parent strictly inside it. -/
structure Step (M : Mat) (i j : Nat) : Prop where
  path : Anc0 M i j
  up : ∀ {q}, TRIO.le1 M q i → entry M 1 q < entry M 1 j → TRIO.le1 M q j
  down : ∀ {q}, TRIO.le1 M q j → q ≠ j → TRIO.le1 M q i

theorem Step.child (ch : j ∈ children M i) : Step M i j :=
  ⟨anc0_of_child ch,guard_child ch,guard_below ch⟩

theorem Step.lower (link : LowerLink M i j) : Step M i j :=
  ⟨link.path,link.up,link.down⟩

theorem Step.pair (ch : c ∈ children M i) (sub : j ∈ children M c)
    (eq : entry M 1 j = entry M 1 c) : Step M i j := by
  refine ⟨(anc0_of_child ch).trans (anc0_of_child sub),
    fun g lt => guard_child sub (guard_child ch g (lt.trans_eq eq)) lt,?_⟩
  intro q gd ne
  have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (Ne.symm ne)
  exact guard_below ch (guard_below sub gd ne) (by rintro rfl;omega)

structure StepAcross (M : Mat) (x a z' e : Nat) : Prop where
  late : z' < e
  source : Step M (x+z') (x+e)
  target : Step M (a+z') (a+e)
  bot : entry M 2 (x+e) = 0

theorem StepAcross.copy (step : StepAcross M x a z' e)
    (br : ZeroBridge M x b a (x+z') (a+z'))
    (mid : entry M 1 (x+e) + entry M 1 a = entry M 1 (a+e) + entry M 1 x)
    (gd : TRIO.le1 M q (x+e)) (hi : entry M 1 x < entry M 1 q) (ne : q ≠ x+e) :
    ∃ k, TRIO.le1 M k (a+e) ∧ entry M 1 q + entry M 1 a = entry M 1 k + entry M 1 x ∧
      (valuation (M.take b)).v q = (valuation M).v k := by
  obtain ⟨k,g,eq,same⟩ := br.copy q (step.source.down gd ne) hi
  have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) (Ne.symm ne)
  exact ⟨k,step.target.up g (by omega),eq,same⟩

theorem StepAcross.ordinary (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (step : StepAcross M x a z' e) (br : ZeroBridge M x b a (x+z') (a+z'))
    (mid : entry M 1 (x+e) + entry M 1 a = entry M 1 (a+e) + entry M 1 x)
    (up : entry M 1 x+1 < entry M 1 (x+e))
    (ll : x+e < b) (bl : b < M.length) (rl : a+e < M.length) (bot : entry M 2 (a+e) = 0)
    (sm : rk true (a+e) < rk true n) (stop : upg M (a+e) = none) :
    (valuation M).v (a+e) ≤ (valuation (M.take b)).v (x+e) := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (x+e))
  have lt := par_lt _ _ _ _ hp
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have gd := le1_par1_up (le1_self (lt.trans (by omega))) hp (by omega)
  obtain ⟨k,g,eq,same⟩ := step.copy br mid gd (by omega) lt.ne
  have par := par_of_window H.std rl g (by omega)
  have dep := (h.rank _ rl).2.2 (by omega)
  have ot := h.sub _ ((par_lt _ _ _ _ par).trans rl) ((dep.1 k par).trans ((h.rank _ rl).1.trans sm))
  rw [read_prefix H.std hv ll lt bl.le (.inl (by rw [par_take M 1 _ ll,hp]))] at same
  rw [(h.cons _ rl).2,vRhs,if_neg (by omega),if_pos bot,par,stop]
  change sf (add ((valuation M).v k) one) ≤ _
  rw [add_one_eq_succ ot,sf_ot (isOT_succ ot)]
  exact succ_le_of_lt (same.symm.trans_lt (strict_ancestor H.std hv ll bl hp))


end ActivePath


#print axioms ActivePath.StepAcross.ordinary
#print axioms ActivePath.Step.pair
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
