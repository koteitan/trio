import Inverse.VaultShortSum

/-! # Passing a two-sided bound up the parent path -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Short

open Socket.Path (quiet spine)

def check (M : Mat) (r : Nat) (π : Nat → Bool) (ρ : Valn) (i : Nat) :=
  if π i then
    match (children M i).reverse with
    | [] => false
    | j::K =>
      decide (j ≤ r) && π j && quiet π K.reverse && K.all (fun k => decide (k < r)) &&
      decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
      passive (ρ.v i) (sumN (K.reverse.map (cnt M ρ i))) (ρ.o j) (ρ.o i)
  else true

section
variable (h : Case M r L)
include h

variable (ht : fixed M π = true) (hp : π (r+L) = true)
include ht hp

theorem read {K : List Nat} (hi : i < r) (he : Ytosk.children M i = K ++ [j])
    (hj : j ≤ r) (hq : quiet π K = true) (hl : ∀ k ∈ K, k < r)
    (hc : Counted M i j)
    (hmid : Band ((valuation M).o r) (block M r L (n+2)) (index M r L (n+2)-1))
    (hprev : j < r → Band ((valuation M).o j) ((valuation (copies M r L (n+2))).o j) (index M r L (n+2)-1))
    (hf : passive ((valuation M).v i) (sumN (K.map (cnt M (valuation M) i)))
      ((valuation M).o j) ((valuation M).o i) = true) :
    Band ((valuation M).o i) ((valuation (copies M r L (n+2))).o i) (index M r L (n+2)-1) := by
  have hn : 2 ≤ n+2 := by omega
  have hs := h.standard_step (n+2)
  have hlen := h.len
  have hot := h.good.ot_o i (by omega)
  rw [(consistent hs.1 hs.2 _ (h.inside hi)).1,oRhs,h.subscript hn ht hp hi]
  rcases hj.eq_or_lt with rfl|hj
  · have hpar := (mem_children_iff.mp (show j ∈ Ytosk.children M i by simp [he])).2
    obtain ⟨harg,ho⟩ := pass hf hot hmid
    rw [h.children hn hpar he,List.map_append,h.left hn ht hp hi hq hl,
      repeated h hpar hc harg]
    exact ho
  have hg : Ytosk.par M 0 r ≠ some i := by
    intro h'
    have hh : r ∈ Ytosk.children M i := mem_children_iff.mpr ⟨by omega,h'⟩
    rw [he,List.mem_append,List.mem_singleton] at hh
    exact hh.elim (fun he' => (lt_irrefl _ (hl r he'))) hj.ne'
  have hch : Ytosk.children (copies M r L (n+2)) i = Ytosk.children M i :=
    children_pre0 h.len h.pos h.par (by omega) hi hg
  have hh := (h.earlier hn hi hj).mpr hc
  obtain ⟨harg,ho⟩ := pass hf hot (hprev hj)
  rw [hch,he,List.map_append,h.left hn ht hp hi hq hl,List.map_singleton,sumN_snoc,
    cnt,if_neg hh.1,if_neg hh.2,add_eq_app harg,sf_ot harg]
  exact ho


end

structure Path (M : Mat) (r L : Nat) (π : Nat → Bool) : Prop where
  last : isOT ((valuation (M.take (r+L))).o r) = true
  drop : Lhd z ((valuation (M.take (r+L))).o r) (omid M r L (valuation M))
  start : π 0 = true
  end_at : π (r+L) = true
  still : fixed M π = true
  pre : (List.range r).all (check M r π (valuation M)) = true

section
variable (h : Case M r L)
include h

variable (ht : Path M r L π)
include ht

theorem along (hi : i < r) (hπ : π i = true) :
    Band ((valuation M).o i) ((valuation (copies M r L (n+2))).o i) (index M r L (n+2)-1) := by
  suffices ∀ m i, r-i ≤ m → i < r → π i = true →
      Band ((valuation M).o i) ((valuation (copies M r L (n+2))).o i) (index M r L (n+2)-1) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp ht.pre i (List.mem_range.mpr hi)
    rw [check,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : Ytosk.children M i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    apply read h ht.still ht.end_at hi hk hj hq _
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩ (first h ht.last ht.drop) _ hf
    · intro k h'
      exact of_decide_eq_true (List.all_eq_true.mp hl _ (by simpa using h'))
    intro hjr
    have := (mem_children (show j ∈ Ytosk.children M i by simp [hk])).1
    exact ih j (by omega) hjr hj'

variable (ha : Atomic M) (hr : 0 < r)
include ha hr

theorem bounds (n : Nat) :
    Band (evaluate M) (evaluate (expand M (n+2))) (index M r L (n+2)-1) := by
  have hs := h.standard_step (n+2)
  have hnM : Atomic (copies M r L (n+2)) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl hr.ne') hi hl⟩
  rw [h.step,Weak.atomic_root hnM hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  exact along h ht hr ht.start

theorem covers (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o 0 (List.length_pos_iff.mpr ha.1)
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  have hb := bounds h ht ha hr i
  have hl : i ≤ index M r L (i+2)-1 := by unfold index;split <;> omega
  exact ⟨((Nested.increasing hc).monotone hl).trans hb.low,
    hb.high.1.trans (Normal.omega_ot ho hc _).2⟩

#print axioms bounds
#print axioms covers
end

end Short
end Ytosk.Inverse.Horizontal
