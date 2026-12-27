import Inverse.VaultShortCases

/-! # One-column blocks in expansions along the third row -/
namespace Ytosk.Inverse.Ladder
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


structure Case (M : Mat) (r d e : Nat) : Prop where
  std : standard M
  len : r+1+1 = M.length
  base : col M r = (d,e,0)
  last : col M (r+1) = (d+1,e+1,1)

structure Run (N : Mat) (r d e n : Nat) : Prop where
  len : N.length = r+n
  item : ∀ i, i < n → col N (r+i) = (d+i,e+i,0)

namespace Case
variable (h : Case M r d e)
include h

theorem par : Ytosk.par M 2 (r+1) = some r := by
  have hp : Ytosk.par M 0 (r+1) = some r := (par0_spec _).mpr
    ⟨by omega,by rw [e0_of_col h.base,e0_of_col h.last];omega,by intros;omega⟩
  have hq : Ytosk.par M 1 (r+1) = some r := by
    rw [Ytosk.par,hp,climb,e1_of_col h.base,e1_of_col h.last,if_pos (by simp)]
  rw [Ytosk.par,hq,climb,e2_of_col h.base,e2_of_col h.last,if_pos (by simp)]

theorem step (n : Nat) : expand M n = TRIO.gexp M r 1 1 1 n := by
  have hl := h.len
  have hx : M.length-1 = r+1 := by omega
  have hs : TRIO.srow M (M.length-1) = 2 := by
    rw [hx,TRIO.srow,← entry_eq,e2_of_col h.last];rfl
  rw [expand_eq_gexp M n (by omega) (fun he => by
    have := he.2.2;rw [hx,← entry_eq,e2_of_col h.last] at this;omega)
    (by rw [hs,hx];exact h.par),hs,hx]
  simp only [← entry_eq,e0_of_col h.last,e0_of_col h.base,e1_of_col h.last,e1_of_col h.base,
    Nat.add_sub_cancel_left]
  rfl

theorem shape (n : Nat) : Run (expand M n) r d e n := by
  rw [h.step]
  refine ⟨by rw [TRIO.gexp_length h.len,Nat.mul_one],fun i hi => ?_⟩
  have he := TRIO.gexp_getD_mir (d0:=1) (d1:=1) h.len hi (by decide : 0 < 1)
  have hh : TRIO.le1 M r r := TRIO.le1_refl (by have := h.len;omega)
  simpa only [col,Nat.mul_one,Nat.add_zero,if_pos hh,← entry_eq,e0_of_col h.base,
    e1_of_col h.base,e2_of_col h.base] using he

theorem standard_step (n : Nat) : standard (expand M n) :=
  (trio.step (⟨_,h.std⟩ : trio.State) n).2

theorem atomic (ha : Atomic M) (hn : 0 < n) : Atomic (expand M n) := by
  rw [h.step]
  exact ⟨List.length_pos_iff.mp (by rw [TRIO.gexp_length h.len,Nat.mul_one];omega),
    fun _ hi hl => positive ha h.len (.inr (by decide)) hi hl⟩
end Case

namespace Run
variable (h : Run N r d e n)
include h

theorem parent (hi : i+1 < n) :
    par N 0 (r+i+1) = some (r+i) ∧ par N 1 (r+i+1) = some (r+i) := by
  have h₁ := h.item i (by omega)
  have h₂ : col N (r+i+1) = (d+(i+1),e+(i+1),0) := h.item _ hi
  have hp : par N 0 (r+i+1) = some (r+i) := (par0_spec _).mpr
    ⟨by omega,by rw [e0_of_col h₁,e0_of_col h₂];omega,by intros;omega⟩
  refine ⟨hp,?_⟩
  rw [par,hp,climb,e1_of_col h₁,e1_of_col h₂,if_pos (by simp)]

theorem children_eq (hi : i+1 < n) : children N (r+i) = [r+i+1] := by
  have hl := h.len
  apply eq_of_sorted_mem _ _ (children_sorted ..) (by simp)
  intro j
  rw [mem_children_iff,List.mem_singleton]
  constructor
  · rintro ⟨hj,he⟩
    have hh := par_lt _ _ _ _ he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
    obtain ⟨k,hk⟩ : ∃ a, k = a+1 := ⟨k-1,by omega⟩
    subst_vars
    have := Option.some.inj (he.symm.trans (h.parent (by omega : k+1 < n)).1)
    omega
  rintro rfl
  exact ⟨by omega,(h.parent hi).1⟩

theorem none (hi : i+1 < n) : upg N (r+i+1) = Option.none := by
  have hl := h.len
  cases he : upg N (r+i+1) with
  | none => rfl
  | some j =>
    obtain ⟨a,hp,hj,hc,_⟩ := upg_spec he
    have := Option.some.inj (hp.symm.trans (h.parent hi).2)
    have h₁ := par_lt _ _ _ _ hj
    have h₂ := upg_lt (by omega : r+i+1 < N.length) he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ j by omega)
    have ht := e2_of_col hc
    rw [e2_of_col (h.item k (by omega))] at ht
    omega

#print axioms none
end Run
end Ytosk.Inverse.Ladder
