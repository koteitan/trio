import Inverse.VaultReturnOpeningTarget

/-! # The source leaf bounds the next return from above -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w : T}

theorem Visit.source_leaf (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w)
    (hc : c ∈ CL M i) (mid : entry M 1 c = entry M 1 i+1) (bot : entry M 2 c = 1)
    (leaf : u ∈ children M c) (e : entry M 1 u = entry M 1 c) (zero : entry M 2 u = 0)
    (ck : c < k) (big : (valuation M).v a < (valuation M).v c) :
    (valuation M).v a ≤ (valuation M).v u := by
  have ci := cl_mem_children hc
  have hk := cl_mem_children step.child
  have hl := (mem_children leaf).2
  have hi := (mem_children ci).1.trans (mem_children ci).2
  have hrk := rank_at_child h step.child
  have rk' := (h.rank _ (mem_children hk).2).1.trans hrk
  have hu : u ∈ CL M c := List.mem_filter.mpr ⟨leaf,decide_eq_true (counted_zero zero)⟩
  have ru := (h.rank _ hl).1.trans ((rank_at_child h hu).trans (rank_at_child h hc))
  have hp := par1_same_of_eq hl (mem_children_iff.mp leaf).2 e
    (par1_of_child (mem_children_iff.mp ci).2 (by omega))
  have gd := le1_par1_up (le1_self hi) hp hl
  have gt := strict_guard h gd (par_lt _ _ _ _ hp).ne' (ru.trans hr)
  rcases step.next with ⟨_,_,eq⟩|⟨_,heart⟩
  · exact eq.trans_le gt.le
  rcases step.place with rfl|⟨ha,lev,top⟩
  · have := heart.mid
    rw [raised_one H h hk ((h.rank _ hi).1.trans hr) heart.bottom (by omega),
      add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans hr))]
    exact succ_le_of_lt gt
  have lt : u < k := sib_before_lt (mem_children_iff.mp hk).2 ci ck leaf
  have path := anc_between (anc0_of_child hk) (u+1) (by have := par_lt _ _ _ _ hp;omega) lt
  have high : entry M 1 i < entry M 1 k := by have := heart.mid;omega
  have kl := (mem_children hk).2
  rcases same_row_next H.std heart.zero ci mid bot leaf e zero (by omega) path with
    jump|⟨child,go⟩
  · rw [upgraded h hl (ru.trans hr) (by omega) zero jump];exact big.le
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have same := t_child_col X (mem_children_iff.mp hk).2 kl top high child lt
  have := X.r1s _ _ (mem_children_iff.mp hk).2
  have jump := go ((e1_of_col same).trans (show entry M 1 k = entry M 1 i+1 by omega)) ((e2_of_col same).trans top)
  have rj := (((h.rank _ hl).2.2 (by omega)).2.1 zero _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) zero jump,step.value]
  rcases lt_or_eq_of_le (show u+1 ≤ k from lt) with l|eq
  · have ready : Ready M (valuation M) rk i :=
      ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
    exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
      (fun _ hx sm => hh _ hx (sm.trans hr)) child hk l high top rj rk'
  rw [eq]


#print axioms Visit.source_leaf
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
