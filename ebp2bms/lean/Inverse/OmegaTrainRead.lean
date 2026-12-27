import Inverse.OmegaTrain

/-! # Values of the blocks in the second expansion -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

namespace Train
variable (h : Train M p d r n j)
include h

theorem marker (hc : Cons M ρ) (hv : ρ.v p = natT r) :
    ρ.v (p+1) = wT ∧ cnt M ρ p (p+1) = ρ.o (p+1) := by
  have hl := h.size
  have ht := h.only (by omega : p ≤ p+1) (by omega)
  have hh : col M (p+2) ≠ bump M (p+1) := by rw [h.railAt (Nat.zero_le _),bump];simp
  constructor
  · rw [(hc _ (by omega : p+1 < M.length)).2,vRhs,e1_of_col h.tag,e2_of_col h.tag,
      if_neg (by omega),if_neg (by decide),h.tag_one,vOpt,hv,ht,List.map_singleton,bumpTerm,if_neg hh]
    cases r <;> rfl
  have hn : topped M (p+1) = false := by rw [topped,ht];simp [hh]
  rw [cnt,if_neg (by rw [h.tag,bump,e1_of_col h.root];simp),if_neg (by simp [hn])]

theorem raised (hc : Cons M ρ) (hv : ρ.v p = natT r)
    (hi : i ≤ n) (hl : p+2+i+1 < M.length) (hz : entry M 2 (p+2+i+1) = 0) :
    ρ.v (p+2+i) = wT := by
  rw [(hc _ (by omega : p+2+i < M.length)).2,vRhs,e1_of_col (h.railAt hi),
    e2_of_col (h.railAt hi),if_neg (by omega),if_pos rfl,h.one hi,vOpt,hv,h.early hi hl hz]
  simp only [(h.marker hc hv).1]
  cases r <;> rfl

theorem through (hc : Cons M ρ) (hv : ρ.v p = natT r)
    (hx : ρ.o (p+2+n) = x) (ho : isOT (psi (natT r) (tower wT x (n+1)) z) = true) :
    ρ.o p = psi (natT r) (tower wT x (n+1)) z := by
  have hl := h.size
  have ht (l i : Nat) (hi : i+l = n) (hh : isOT (tower wT x l) = true) :
      ρ.o (p+2+i) = tower wT x l := by
    induction l generalizing i with
    | zero => rw [show i = n by omega];exact hx
    | succ l ih =>
      have hb := isOT_arg hh
      have hz : entry M 2 (p+2+i+1) = 0 := by
        rw [Nat.add_assoc (p+2)];exact e2_of_col (h.railAt (by omega))
      rw [(hc _ (by omega : p+2+i < M.length)).1,oRhs,h.raised hc hv (by omega) (by omega) hz,
        h.only (by omega) (by omega),List.map_singleton,Lift.clean hz,Nat.add_assoc (p+2),
        ih (i+1) (by omega) hb,sumN_single hb]
      exact sf_ot hh
  have hm := isOT_arg ho
  have hb := isOT_arg hm
  have hy : ρ.o (p+1) = tower wT x (n+1) := by
    rw [(hc _ (by omega : p+1 < M.length)).1,oRhs,(h.marker hc hv).1,
      h.only (by omega) (by omega),List.map_singleton,Lift.clean (e2_of_col (h.railAt (Nat.zero_le _))),
      ht n 0 (by omega) hb,sumN_single hb]
    exact sf_ot hm
  rw [(hc _ (by omega : p < M.length)).1,oRhs,hv,h.only le_rfl (by omega),List.map_singleton,
    (h.marker hc hv).2,hy,sumN_single hm]
  exact sf_ot ho

theorem value (hc : Cons M ρ) (ctx : Context M ρ p r)
    (endAt : M.length = p+(train d r n (j+1)).length) : ρ.o p = gamma n r j := by
  induction j generalizing p d with
  | zero =>
    have hl : p+2+n+1 = M.length := by
      rw [endAt,train_next,show train _ _ _ 0 = [] from rfl,List.append_nil,cell_len];omega
    have hv := ctx.sub hc (by omega) h.root h.tag
    apply h.through (x := Om (idx r)) hc hv _ ((valid n r).valid (isOT_natT _))
    rw [(hc _ (by omega : p+2+n < M.length)).1,oRhs,(hc _ (by omega : p+2+n < M.length)).2,
      vRhs,e1_of_col (h.railAt le_rfl),e2_of_col (h.railAt le_rfl),if_neg (by omega),if_pos rfl,
      h.one le_rfl,vOpt,hv,upg,if_pos (.inr (.inr hl)),children_last_nil hl,List.map_nil,sumN_nil]
    change sf (Om (sf (add _ Ytosk.one))) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
    exact sf_ot (isOT_om.mpr (isOT_natT _))
  | succ j ih =>
    have h' := h.more
    have hl := h'.size
    have hv := ctx.sub hc (by omega) h.root h.tag
    have ht := ih h' (h.advance ctx (by omega)) (by
      rw [train_next,List.length_append,cell_len] at endAt;omega)
    have hz : entry M 2 (p+2+n+1) = 0 := by
      rw [show p+2+n+1 = p+(n+3) by omega];exact e2_of_col h'.root
    have ho := stage_node n r j r
    rw [gamma_next]
    rw [stage,tower,← tower_move] at ho ⊢
    apply h.through (x := psi wT (gamma n r j) z) hc hv _ ho
    have hm : isOT (tower wT (psi wT (gamma n r j) z) (n+1)) = true := isOT_arg ho
    have hs : isOT (psi wT (gamma n r j) z) = true := by
      have hh (t : T) (l : Nat) (hh : isOT (tower wT t l) = true) : isOT t = true := by
        induction l with
        | zero => exact hh
        | succ l ih => exact ih (isOT_arg hh)
      exact hh _ _ hm
    rw [(hc _ (by omega : p+2+n < M.length)).1,oRhs,h.raised hc hv le_rfl (by omega) hz,
      h.only (by omega) (by omega),List.map_singleton,Lift.clean hz,
      show p+2+n+1 = p+(n+3) by omega,ht,sumN_single (isOT_arg hs)]
    exact sf_ot hs

end Train
#print axioms Train.value
end Ytosk.Inverse.Index.OmegaTower
