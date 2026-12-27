import Inverse.SuccRail

/-! # Reading repeated successor blocks with the ytosk equations -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)


theorem base_ot (h : isOT (tower s x n) = true) : isOT x = true := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (isOT_arg h)

namespace Train
theorem through (h : Train M p d r n j t) (hc : Cons M ρ) (hv : ρ.v p = a)
    (hx : (p+(n+2) = M.length ∧ x = z) ∨
      (p+(n+2) < t ∧ entry M 2 (p+(n+2)) = 0 ∧ ρ.o (p+(n+2)) = x))
    (ho : isOT (psi a (tower (succ a) x (n+1)) z) = true) :
    ρ.o p = psi a (tower (succ a) x (n+1)) z := by
  have hl := h.size
  have hbnd := h.bound
  have ha := isOT_sub ho
  have ht (l i : Nat) (hi : i+l = n) (hh : isOT (tower (succ a) x (l+1)) = true) :
      ρ.o (p+1+i) = tower (succ a) x (l+1) := by
    have hb := isOT_arg hh
    induction l generalizing i with
    | zero =>
      have he : p+1+i+1 = p+(n+2) := by omega
      have hz : p+1+i+1 < M.length → entry M 2 (p+1+i+1) = 0 := by
        rw [he];rcases hx with h'|h'
        · omega
        exact fun _ => h'.2.1
      rw [(hc _ (by omega : p+1+i < M.length)).1,oRhs,h.vertical hc hv ha (by omega) hz]
      have hy : sumN ((children M (p+1+i)).map (cnt M ρ (p+1+i))) = x := by
        rcases hx with ⟨he',rfl⟩|⟨he',hz',hx⟩
        · rw [children_last_nil (he.trans he'),List.map_nil,sumN_nil]
        rw [h.only (by omega) (by omega),List.map_singleton,he,Lift.clean hz',hx];exact sumN_single hb
      rw [hy];exact sf_ot hh
    | succ l ih =>
      have hz : entry M 2 (p+1+i+1) = 0 := by
        rw [Nat.add_assoc (p+1)];exact e2_of_col (h.railAt (by omega))
      rw [(hc _ (by omega : p+1+i < M.length)).1,oRhs,h.vertical hc hv ha (by omega) (fun _ => hz),
        h.only (by omega) (by omega),List.map_singleton,Lift.clean hz,Nat.add_assoc (p+1),
        ih (i+1) (by omega) hb (isOT_arg hb),sumN_single hb]
      exact sf_ot hh
  have hb := isOT_arg ho
  rw [(hc _ (by omega : p < M.length)).1,oRhs,hv,h.only le_rfl (by omega),List.map_singleton,
    Lift.clean (e2_of_col (h.railAt (Nat.zero_le n))),ht n 0 (by omega) hb,sumN_single hb]
  exact sf_ot ho

theorem value (h : Train M p d r n j) (hc : Cons M ρ) (hv : ρ.v p = a) (ho : isOT (gamma a n j) = true)
    (hend : M.length = p+(train d r n (j+1)).length) : ρ.o p = gamma a n j := by
  induction j generalizing p d with
  | zero =>
    exact h.through (x := z) hc hv (.inl ⟨by
      rw [hend,train_next,show train _ _ _ 0 = [] from rfl,List.append_nil,cell_len],rfl⟩) ho
  | succ j ih =>
    have g := h.more
    rw [gamma_next] at ho ⊢
    apply h.through (x := gamma a n j) hc hv _ ho
    refine .inr ⟨by have := g.size;omega,e2_of_col g.root,?_⟩
    exact ih g ((h.again g hc).trans hv) (base_ot (s := succ a) (n := n+1) (isOT_arg ho))
      (by rw [train_next,List.length_append,cell_len] at hend;omega)
end Train

theorem rise (d r n j : Nat) (a : T) :
    Rise (train d r n (j+2)) d r a (succ a) (tower (succ a) (gamma a n j) n) := by
  have hh : Shape (train d r n (j+2)) d r := by
    refine ⟨by rw [train_next];simp;omega,?_,⟨0,?_⟩,?_⟩
    · rw [train_next];rfl
    · rw [train_next,cell,rail_head];rfl
    intro i hi hi'
    rw [train_depth hi'];omega
  refine ⟨hh,lt_succ_self _,?_⟩
  intro P M ρ he hc hv ha hg
  have h := train_view he
  have ho : isOT (gamma a n (j+1)) = true := by
    rw [gamma_next];exact hg.valid ha
  rw [h.value hc hv ho (by rw [he,List.length_append]),gamma_next];rfl

#print axioms rise
end Ytosk.Inverse.Index.SuccTower
