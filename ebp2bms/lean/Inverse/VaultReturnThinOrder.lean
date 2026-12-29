import Inverse.VaultReturnThinLoss

/-! # For thin branches an argument comparison implies a lexicographic bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Thin.no_outrun (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (small : r < rk true n) {L : List T} (thin : Thin M i) (hi : i < M.length) (hr : rk true i ≤ r)
    (row : Row L) (bound : ∀ e ∈ L, lev e ≤ succ ((valuation M).v i))
    (hit : spArg ((valuation M).v i) z (sumN L) ≤ argAt M i) :
    ¬ Outrun L (kids M i) := by
  suffices ∀ j i, rk true i < j → ∀ L, Thin M i → i < M.length → rk true i ≤ r →
      Row L → (∀ e ∈ L, lev e ≤ succ ((valuation M).v i)) →
      spArg ((valuation M).v i) z (sumN L) ≤ argAt M i → ¬ Outrun L (kids M i) by
    exact this _ i (Nat.lt_succ_self _) L thin hi hr row bound hit
  intro j
  induction j with
  | zero => intro _ lt;omega
  | succ j ih =>
    intro i lt L thin hi hr row bound hit win
    have sm := hr.trans_lt small
    have prev : Before M p rk (rk true i) := fun nn gt => prior nn (gt.trans_le hr)
    obtain ⟨P,l,R,w,e,x,u,b,el,er,drop,hm,ge,low,big⟩ :=
      win.rewrite (V:=(valuation M).v i) row (earlier_row h hh hi sm) hit
    have above : w ≤ succ ((valuation M).v i) :=
      bound (psi w e z) (by rw [el];simp)
    have eq := ge.antisymm (lt_succ_iff.mp (low.trans_le above))
    obtain rfl := eq
    have member : psi ((valuation M).v i) b z ∈ kids M i := by rw [er];exact List.mem_append_right _ hm
    obtain ⟨k,hk,ek⟩ := List.mem_map.mp member
    have child := cl_mem_children hk
    have kl := (mem_children child).2
    have rank := rank_at_child h hk
    have ho := (output h hh kl (rank.trans sm)).1
    rw [ek] at ho
    obtain ⟨same,rfl,_⟩ := psi.inj ho
    have mid : entry M 1 i = entry M 1 k := by
      rcases lt_trichotomy (entry M 1 i) (entry M 1 k) with up|e|down
      · exact ((h.higher _ k i le_rfl (((h.rank _ kl).1.trans rank).trans sm)
          kl (by omega) (par1_of_child (mem_children_iff.mp child).2 up)).ne same).elim
      · exact e
      exact ((child_below_parent H h hh prev child ((h.rank _ kl).1.trans rank) sm down).ne same.symm).elim
    have peer : Immediate M i k := ⟨child,mid,thin.1,thin.2 _ child⟩
    have parts : L = (P ++ [psi w e z]) ++ l := by simp [el]
    rw [parts] at row bound
    have short := initial_row row
    have no := peer.no_thin_loss H hv h hh thin prior lower sharp hr rank small
    rw [er,← same] at no
    apply ih k (by omega) (P ++ [psi w e z]) (thin.descend H.std child mid.le) kl
      (rank.le.trans hr) short
    · rw [← same]
      exact fun _ he => bound _ (List.mem_append_left _ he)
    · rw [← same,row_step short low low]
      exact big
    exact of_not_not fun ne => no (late_loss drop (row_level short low) ne)

theorem Thin.earlier_row_bound (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (sm : rk true i < rk true n)
    (thin : Thin M i) : ∀ e ∈ kids M i, lev e ≤ succ ((valuation M).v i) := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  have ch := cl_mem_children hk
  obtain ⟨lt,len⟩ := mem_children ch
  have rank := rank_at_child h hk
  rw [(output h hh len (rank.trans sm)).1,lev_psi,← add_one_eq_succ
    (h.sub _ (lt.trans len) ((h.rank _ (lt.trans len)).1.trans sm))]
  exact thin.bound H h hh prev ch ((h.rank _ len).1.trans rank) sm


#print axioms Thin.no_outrun
#print axioms Thin.earlier_row_bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
