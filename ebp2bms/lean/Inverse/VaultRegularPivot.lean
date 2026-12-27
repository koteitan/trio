import Inverse.VaultRegularTwo

/-! # Child order for every row-one expansion follows from output standardness -/
namespace Ytosk.Inverse.Regularity
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Extension Extension.Walk V3Main.SeedPF ACpF

open ASib

open Truncation (Outputs)
open Pivot Pivot.Local
variable (h : Pivot.Case M r L d)

theorem of_dec (hs : standard N) (ho : Outputs N) (hd : ∀ i, i < N.length → Dec N i) :
    Good3 N (valuation N) := by
  obtain ⟨_,R⟩ := rk_std hs.1 hs.2
  exact ⟨ho,ot_v_of_o (consistent hs.1 hs.2) R ho,hd⟩

include h
theorem shift_dec (hg : Good3 M (valuation M)) (hn : 2 ≤ n)
    (hd : ∀ i, r ≤ i → i < (expand M (n-1)).length → Dec (expand M (n-1)) i)
    (hi : r+L ≤ i) (hl : i < (expand M n).length) : Dec (expand M n) i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [h.step,len_N h.len hn] at hl
  rw [Dec,shift h hg hn (by omega)]
  exact hd _ (by omega) (by rw [h.step,len_P h.len];omega)

theorem doubleShort (hg : Good3 M (valuation M)) (ht : Outputs (M.take (r+L)))
    (ho : ∀ m, Outputs (expand M (m+2))) (hL : L=1) :
    Good3 (expand M 2) (valuation (expand M 2)) := by
  have hs (n) : standard (expand M n) := ⟨.exp _ h.std.1,expand_ne_SRO h.std.1 _⟩
  have hl : (expand M 2).length = r+2 := by rw [h.step,len_N h.len (by decide),hL]
  have hl' : (expand M 3).length = r+3 := by rw [h.step,len_N h.len (by decide),hL]
  have hd (i) (hi : r ≤ i) (hi' : i < (expand M 2).length) : Dec (expand M 2) i := by
    rw [Dec,cvals_eq_mapC (consistent (hs 2).1 (hs 2).2),List.pairwise_map]
    apply (cl_sorted _ _).imp_of_mem
    intro a b ha hb _
    have hmem (j) (hj : j ∈ CL (expand M 2) i) : j = r+1 := by
      obtain ⟨_,_⟩ := mem_children (cl_mem_children hj);omega
    simp only [hmem _ ha,hmem _ hb,le_refl]
  have hg' : Good3 (expand M 3) (valuation (expand M 3)) := by
    apply of_dec (hs 3) (ho 1)
    intro i hi
    rcases Nat.lt_or_ge i (r+L) with hp|hp
    · exact many h hg ht (fun m => ho (m+1)) hp 0
    exact shift_dec h hg (by decide : 2 ≤ 3) hd hp hi
  obtain ⟨A,hA⟩ := expansion_prefix M (by decide : 2 ≤ 3)
  have he : (expand M 3).take (r+2) = expand M 2 := by rw [hA,← hl,List.take_left]
  have hx : Outputs ((expand M 3).take (r+2)) := by rw [he];exact ho 0
  have hu := (Truncation.erase (hs 3) hl'.symm hg' hx).1
  rwa [he] at hu

theorem pivot (hg : Good3 M (valuation M)) (ht : Outputs (M.take (r+L)))
    (ho : ∀ m, Outputs (expand M (m+2))) (n : Nat) :
    Good3 (expand M (n+2)) (valuation (expand M (n+2))) := by
  have hs (n) : standard (expand M n) := ⟨.exp _ h.std.1,expand_ne_SRO h.std.1 _⟩
  induction n with
  | zero =>
    by_cases hL : L = 1
    · exact doubleShort h hg ht ho hL
    apply of_dec (hs 2) (ho 0)
    intro i hi
    rcases Nat.lt_or_ge i (r+L) with hp|hp
    · exact two h hg ht (ho 0) (by have := h.pos;omega) hp
    apply shift_dec h hg (by decide : 2 ≤ 2) _ hp hi
    have he : expand M (2-1) = M.take (r+L) := by
      rw [show 2-1=1 by rfl,expand_one,← h.len];rfl
    rw [he]
    exact fun i _ hi => (Truncation.erase h.std h.len hg ht).1.dec i hi
  | succ n ih =>
    apply of_dec (hs _) (ho (n+1))
    intro i hi
    rcases Nat.lt_or_ge i (r+L) with hp|hp
    · exact many h hg ht (fun m => ho (m+1)) hp n
    exact shift_dec h hg (by omega) (fun i _ hi => ih.dec _ hi) hp hi

#print axioms pivot

end Ytosk.Inverse.Regularity

