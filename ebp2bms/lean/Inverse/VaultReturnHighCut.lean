import Inverse.VaultReturnHighLoss

/-! # A reversal at a high term must involve a new counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem earlier_row (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hi : i < M.length) (hr : rk true i < rk true n) : Row (kids M i) :=
  ⟨List.forall_mem_map.mpr (output h hh hi hr).2,hh _ hi hr⟩

theorem rank_at_child (h : Ready M (valuation M) rk n) (hc : c ∈ CL M i) :
    rk true c < rk true i := by
  have child := cl_mem_children hc
  obtain ⟨ic,hl⟩ := mem_children child
  have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp hc).2
  exact (h.rank _ (ic.trans hl)).2.1 _ child cnt.1 cnt.2

theorem HighLoss.cut (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hi : rk true i < rk true n) (ha : rk true a < rk true n) (hl : a < M.length)
    (ht : t < M.length) (loss : HighLoss ((valuation M).v a) (kids M i) (kids M a)) :
    HighLoss ((valuation M).v a) (kids (M.take t) i) (kids M a) := by
  obtain ⟨L,e⟩ := cl_extend H.std hv ht.le i
  rw [Divergence.kids,e,List.map_append] at loss
  apply loss.truncate (earlier_row h hh hl ha)
  intro c hc
  have hm : c ∈ CL M i := by rw [e];exact List.mem_append_left _ hc
  have := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at this
  have := H.len
  exact (prior_le H.std hv (by omega) (by omega : t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).1 ((rank_at_child h hm).trans hi))

structure ExtraHigh (M : Mat) (d j t s k : Nat) : Prop where
  fresh : Fresh M d j t s
  tail : ∃ R, CL M (j+s) = CL (M.take (j+t)) (j+s) ++ k::R
  high : LargeAt ((valuation M).v (j+s)) ((valuation M).o k)
  bound : ∀ c, CL (M.take (d+t+1)) (d+s) = CL (M.take (d+t)) (d+s) ++ [c] →
    (valuation (M.take (d+t+1))).o c ≤ (valuation M).o k

theorem ExtraHigh.counted (h : ExtraHigh M d j t s k) : k ∈ CL M (j+s) := by
  obtain ⟨R,e⟩ := h.tail
  simp [e]

theorem Stage.extra_high (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (loss : HighLoss ((valuation M).v (j+s)) (kids (M.take (d+t+1)) (d+s)) (kids M (j+s))) :
    ∃ k, ExtraHigh M d j t s k := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have ht : Prior (M.take (d+t+1)) := by
    intro b hb
    rw [List.length_take] at hb
    rw [List.take_take,min_eq_left (by omega)]
    exact hv _ (by omega)
  obtain ⟨L,el⟩ := cl_extend (Sibling.take g.std) ht
    (by rw [List.length_take];omega : d+t ≤ (M.take (d+t+1)).length) (d+s)
  rw [List.take_take,min_eq_left (by omega)] at el
  obtain ⟨R,er⟩ := cl_extend g.std hv g.size.le (j+s)
  have ec := g.cl (by omega : d ≤ d+s) (by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at ec
  have right := earlier_row h hh (by omega : j+s < M.length) ctx.small
  unfold Divergence.kids at right loss
  rw [er,List.map_append] at right
  rw [el,er,ec,List.map_append,List.map_append,List.map_map] at loss
  obtain ⟨common,tail⟩ := loss.strip (by
    intro c hc
    have hm : shk d (j-d) c ∈ CL M (j+s) := by
      rw [er,ec];exact List.mem_append_left _ (List.mem_map_of_mem hc)
    obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
    rw [List.length_take] at hl
    have hr := rank_at_child h hm
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    simp only [Function.comp_apply,show shk d (j-d) (d+v) = j+v by rw [shk,if_pos (by omega)];omega] at hr ⊢
    exact ctx.inside true _ (by omega) hr)
  obtain ⟨x,r,eq,hi⟩ := tail.head (row_append (a:=z) right).1
  cases R with
  | nil => cases eq
  | cons k R =>
    cases eq
    refine ⟨k,⟨(CL (M.take (d+t)) (d+s)).map (valuation (M.take (d+t+1))).o,L.map (valuation (M.take (d+t+1))).o,(k::R).map (valuation M).o,
      ?_,?_,?_,List.cons_ne_nil _ _⟩,⟨R,er⟩,hi,?_⟩
    · rw [List.length_map,g.cl_length ctx.within]
    · rw [Divergence.kids,el,List.map_append]
    · rw [Divergence.kids,er,ec,List.map_append,List.map_map,common]
    intro c he
    have eql := List.append_cancel_left (el.symm.trans he)
    subst L
    simp only [List.map_cons,List.map_nil] at tail
    generalize (valuation (M.take (d+t+1))).o c = u, (valuation M).o k = v at tail ⊢
    cases tail with
    | greater _ gt => exact gt.le
    | skip => exact le_rfl


#print axioms HighLoss.cut
#print axioms Stage.extra_high
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
