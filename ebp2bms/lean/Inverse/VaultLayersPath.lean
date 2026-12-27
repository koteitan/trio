import Inverse.VaultLayersPass

/-! # Reading a shortened copy through an arbitrary chain of parent columns -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Layers
open Short (Band Between)
open ThirdRow.Rising (Wrapped high_tail plain expose expose_ok erase)
variable {B X : T}

open Socket.Path (quiet spine)

def finalTerm (M : Mat) (r L : Nat) := (valuation (M.take (r+L))).o r

def test (d : Nat) (X : T) (M : Mat) (r : Nat) (π : Nat → Bool) (ρ : Valn) (i : Nat) :=
  if π i then
    match (children M i).reverse with
    | [] => false
    | j::K =>
      let a := ρ.v i
      let x := sumN (K.reverse.map (cnt M ρ i))
      decide (j ≤ r) && π j && quiet π K.reverse && K.all (fun k => decide (k < r)) &&
      decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
      (if j = r then first d a x (ρ.o j) (ρ.o i) else pass (ρ.o r) X a x (ρ.v j) (ρ.o j) (ρ.o i))
  else true

structure Path (M : Mat) (r L d : Nat) (π : Nat → Bool) : Prop where
  principal : last ((valuation M).o r) = (valuation M).o r
  final : Single (finalTerm M r L)
  drop : Lhd z (finalTerm M r L) (omid M r L (valuation M))
  cf : cof ((valuation M).o r) = .omega
  start : π 0 = true
  end_at : π (r+L) = true
  still : fixed M π = true
  pre : (List.range r).all (test d (finalTerm M r L) M r π (valuation M)) = true

def At (M : Mat) (r L d n i : Nat) (y : T) :=
  Layer ((valuation M).o r) (finalTerm M r L) ((valuation M).v i) ((valuation M).o i)
    y (index M r L (n+4)-2+d)

section
variable (h : Case M r L) (ht : Path M r L d π)
include h ht

theorem read {K : List Nat} (hi : i < r) (he : Ytosk.children M i = K ++ [j])
    (hj : j ≤ r) (hq : quiet π K = true) (hl : ∀ k ∈ K, k < r)
    (hc : Counted M i j)
    (hprev : j < r → At M r L d n j ((valuation (copies M r L (n+4))).o j))
    (hf : (if j = r then first d ((valuation M).v i) (sumN (K.map (cnt M (valuation M) i)))
        ((valuation M).o j) ((valuation M).o i)
      else pass ((valuation M).o r) (finalTerm M r L) ((valuation M).v i)
        (sumN (K.map (cnt M (valuation M) i))) ((valuation M).v j)
        ((valuation M).o j) ((valuation M).o i)) = true) :
    At M r L d n i ((valuation (copies M r L (n+4))).o i) := by
  have hn : 2 ≤ n+4 := by omega
  have hs := h.standard_step (n+4)
  have hlen := h.len
  have hot := h.good.ot_o i (by omega)
  have hk : 1 ≤ index M r L (n+4)-2+d := by unfold index;split <;> omega
  rw [(consistent hs.1 hs.2 _ (h.inside hi)).1,oRhs,h.subscript hn ht.still ht.end_at hi]
  rcases hj.eq_or_lt with rfl|hj
  · rw [if_pos rfl] at hf
    have hpar := (mem_children_iff.mp (show j ∈ Ytosk.children M i by simp [he])).2
    obtain ⟨harg,ho⟩ := enter hf hot h.mid ht.principal ht.final ht.drop ht.cf
      (index M j L (n+4)-2)
    have he' : index M j L (n+4)-2+1 = index M j L (n+4)-1 := by unfold index;split <;> omega
    rw [he'] at harg ho
    rw [h.children hn hpar he,List.map_append,h.left hn ht.still ht.end_at hi hq hl,
      Short.repeated h (n:=n+2) hpar hc harg]
    exact ho
  rw [if_neg hj.ne] at hf
  have hg : Ytosk.par M 0 r ≠ some i := by
    intro h'
    have hh : r ∈ Ytosk.children M i := mem_children_iff.mpr ⟨by omega,h'⟩
    rw [he,List.mem_append,List.mem_singleton] at hh
    exact hh.elim (fun he' => (lt_irrefl _ (hl r he'))) hj.ne'
  have hch : Ytosk.children (copies M r L (n+4)) i = Ytosk.children M i :=
    children_pre0 h.len h.pos h.par (by omega) hi hg
  have hh := (h.earlier hn hi hj).mpr hc
  obtain ⟨_,ho⟩ := through hf hot hk (hprev hj)
  rw [hch,he,List.map_append,h.left hn ht.still ht.end_at hi hq hl,List.map_singleton,sumN_snoc,
    cnt,if_neg hh.1,if_neg hh.2]
  exact ho

theorem along (hi : i < r) (hπ : π i = true) :
    At M r L d n i ((valuation (copies M r L (n+4))).o i) := by
  suffices ∀ m i, r-i ≤ m → i < r → π i = true →
      At M r L d n i ((valuation (copies M r L (n+4))).o i) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp ht.pre i (List.mem_range.mpr hi)
    rw [test,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : Ytosk.children M i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    apply read h ht hi hk hj hq _
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩ _ hf
    · intro k h'
      exact of_decide_eq_true (List.all_eq_true.mp hl _ (by simpa using h'))
    intro hjr
    have := (mem_children (show j ∈ Ytosk.children M i by simp [hk])).1
    exact ih j (by omega) hjr hj'


variable (ha : Atomic M) (hr : 0 < r)
include ha hr

theorem bounds (n : Nat) :
    Band (evaluate M) (evaluate (expand M (n+4))) (index M r L (n+4)-2+d) := by
  have hs := h.standard_step (n+4)
  have hnM : Atomic (copies M r L (n+4)) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl hr.ne') hi hl⟩
  rw [h.step,Weak.atomic_root hnM hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  exact Layer.band (along h ht hr ht.start) (h.good.ot_o _ (by have := h.len;omega))

theorem covers (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o 0 (List.length_pos_iff.mpr ha.1)
  refine ⟨ho,fun i => ⟨i+4,by omega,?_⟩⟩
  have hb := bounds h ht ha hr i
  have hl : i ≤ index M r L (i+4)-2+d := by unfold index;split <;> omega
  exact ⟨((Nested.increasing hc).monotone hl).trans hb.low,
    hb.high.1.trans (Normal.omega_ot ho hc _).2⟩

#print axioms bounds
#print axioms covers
end


end Layers
end Ytosk.Inverse.Horizontal
