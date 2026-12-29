import Inverse.VaultReturnRowLe

/-! # A reversal on the shifted prefix must cross the target at the very last shifted summand -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L P : List T} {w : T}

theorem LastRise.full (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ e, kids (M.take (x+t)) x = P ++ [e] ∧
      sh ((valuation M).v y) ((valuation M).v i) e < w ∧
      w ≤ sh ((valuation M).v y) ((valuation M).v a) e := by
  have sm := last.path.rank.trans_lt hr
  have := last.heart.before
  have := v.finish.before
  have := v.finish.size
  have hi := last.heart.before.trans last.size
  have ov := h.sub _ hy ((h.rank _ hy).1.trans hr)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have ow := h.sub _ last.size ((h.rank _ last.size).1.trans (last.smaller.trans sm))
  have le := shorter_row H hv h hh sm (by omega : i+t < M.length)
  obtain ⟨e,R,er,lt,_⟩ := last.drop
  rw [v.prior t v.finish.pos le_rfl,er] at le
  have lost := miss
  have term := v.finish.rows t v.finish.pos le_rfl
  rw [term] at lost
  have row := short_row H.std hv v.finish.pos (by omega : x+t < M.length)
  exact RowLe.last ov ou ow ge v.finish.ge (fun _ he => (row.1 _ he).1)
    (fun _ he => (last.sorted.1 _ (List.mem_append_left _ he)).1) v.fixed v.bound le lt lost

theorem LastRise.full_source (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) (miss : ¬ Outrun (P ++ [w]) (kids (M.take (a+t)) a)) :
    ∃ D c, CL (M.take (i+t)) i = D ++ [c] ∧ D.length = P.length ∧
      (valuation (M.take (i+t))).o c < w ∧
      w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+t))).o c) := by
  obtain ⟨e,eq,lt,le⟩ := last.full H hv h hh hy hr v ge miss
  have start := v.prior t v.finish.pos le_rfl
  rw [eq,List.map_append,List.map_singleton] at start
  obtain ⟨D,c,R,he,hd,hc⟩ := map_split start
  have len := congrArg List.length start
  rw [Divergence.kids,he] at len
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at len
  have dl := congrArg List.length hd
  simp only [List.length_map] at dl
  have empty := List.length_eq_zero_iff.mp (show R.length = 0 by omega)
  subst R
  refine ⟨D,c,he,dl,hc.trans_lt lt,?_⟩
  have hi := last.heart.before.trans last.size
  have ov := h.sub _ hy ((h.rank _ hy).1.trans hr)
  have ou := h.sub _ hi ((h.rank _ hi).1.trans (last.path.rank.trans_lt hr))
  have := v.finish.before
  have := v.finish.size
  have row := short_row H.std hv v.finish.pos (by omega : x+t < M.length)
  rw [eq] at row
  rw [hc,join_sh ov ou ge (row.1 e (by simp)).1]
  exact le


#print axioms LastRise.full
#print axioms LastRise.full_source
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
