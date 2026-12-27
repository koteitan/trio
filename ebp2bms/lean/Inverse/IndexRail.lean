import Inverse.IndexGap

/-! # A horizontal chain under a common row-one parent -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q k m : Nat} {y : T}

def rail (d j n : Nat) : Mat := (List.range n).map fun t => (d+t,j,0)
@[simp] theorem rail_len (d j n : Nat) : (rail d j n).length = n := by simp [rail]
theorem rail_append (d j n : Nat) : rail d j (n+1) = rail d j n ++ [(d+n,j,0)] := by
  simp [rail,List.range_succ]

structure Rail (M : Mat) (p d j n : Nat) : Prop where
  len : p+n < M.length
  atCol : ∀ i ≤ n, col M (p+i) = (d+i,j+1,0)
  stop : p+n+1 < M.length → entry M 0 (p+n+1) ≤ d

theorem railway (he : M = (P ++ rail d (j+1) (n+1)) ++ Q)
    (hs : Q ≠ [] → entry Q 0 0 ≤ d) : Rail M P.length d j n := by
  have hl : M.length = P.length+(n+1)+Q.length := by rw [he,List.length_append,List.length_append,rail_len]
  refine ⟨by omega,?_,?_⟩
  · intro i hi
    rw [he,List.append_assoc,Blocks.col_right,
        ← col_take _ (show i < (rail d (j+1) (n+1)).length by simp;omega),List.take_left]
    simp [col,rail,List.getD_eq_getElem?_getD,hi]
  intro hh
  rw [he,show P.length+n+1 = (P++rail d (j+1) (n+1)).length+0 by simp [Nat.add_assoc],
      Blocks.ent_right]
  exact hs (List.length_pos_iff.mp (by omega))

def tower (s y : T) : Nat → T
  | 0 => y
  | n+1 => psi s (tower s y n) z

namespace Rail
variable (h : Rail M p d j n)
include h

theorem north (hi : i < n) : par M 0 (p+i+1) = some (p+i) := by
  rw [par0_spec,e0_of_col (h.atCol i hi.le),Nat.add_assoc p,e0_of_col (h.atCol (i+1) hi)]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem first (hm : par M 1 p = some m) (hi : i ≤ n) : par M 1 (p+i) = some m := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    rw [← Nat.add_assoc,par,h.north hi,climb,if_neg (by
      rw [decide_eq_true_eq,Nat.add_assoc p,e1_of_col (h.atCol i (by omega)),e1_of_col (h.atCol _ hi)];omega)]
    have hh := ih (by omega)
    rw [par] at hh
    rw [Nat.add_assoc p,e1_of_col (h.atCol _ hi)]
    rw [e1_of_col (h.atCol i (by omega))] at hh
    exact hh

theorem skip {test : Nat → Bool} (ht : ∀ t < n, test (p+t) = false) (hi : i ≤ n) :
    climb (par M 0) test (p+i+1) (par M 0 (p+i)) =
      climb (par M 0) test (p+1) (par M 0 p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,h.north hi,climb,ht _ hi,if_neg (by decide : ¬false = true)]
    exact ih (by omega)

theorem limits (hi : i ≤ n) (ht : q < M.length) (hh : par M 0 q = some (p+i)) :
    q = p+i+1 ∧ i < n := by
  obtain ⟨hl,he,hg⟩ := (par0_spec M).mp hh
  rw [e0_of_col (h.atCol _ hi)] at he
  have hq : q ≤ p+n := by
    by_contra hq
    have hs := h.stop (by omega)
    rcases (show p+n+1 ≤ q by omega).eq_or_lt with rfl|hu
    · omega
    have := hg _ (by omega) hu;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ q by omega)
  have hl' : k = i+1 := by
    by_contra hn
    have ht := hg (p+(i+1)) (by omega) (by omega)
    rw [e0_of_col (h.atCol k (by omega)),e0_of_col (h.atCol _ (by omega))] at ht;omega
  exact ⟨by omega,by omega⟩

theorem leaf : children M (p+n) = [] := by
  apply children_eq_of (by simp)
  intro i
  simp only [List.not_mem_nil,iff_false]
  rintro ⟨hi,hp⟩
  exact lt_irrefl _ (h.limits le_rfl hi hp).2

theorem branch (hi : i < n) : children M (p+i) = [p+i+1] := by
  apply children_eq_of (by simp)
  intro q
  rw [List.mem_singleton]
  refine ⟨fun ⟨hl,hp⟩ => (h.limits hi.le hl hp).1,?_⟩
  rintro rfl;exact ⟨by have := h.len;omega,h.north hi⟩

theorem value (hc : Cons M ρ) (hv : ∀ i < n, ρ.v (p+i) = s)
    (he : ρ.o (p+n) = y) (ho : isOT (tower s y n) = true) :
    ρ.o p = tower s y n := by
  suffices ∀ k i, i+k = n → isOT (tower s y k) = true → ρ.o (p+i) = tower s y k from
    this n 0 (by omega) ho
  intro k
  induction k with
  | zero => intro i hi _;rw [show i = n by omega];exact he
  | succ k ih =>
    intro i hi ht
    have hi' : i < n := by omega
    have hf := (isOT_psi_iff.mp ht).2.1
    have hh : ρ.o (p+i+1) = tower s y k := ih (i+1) (by omega) hf
    have he' : entry M 2 (p+i+1) = 0 := by rw [Nat.add_assoc p];exact e2_of_col (h.atCol _ hi')
    rw [(hc _ (by have := h.len;omega : p+i < M.length)).1,oRhs,hv _ hi',h.branch hi',
      List.map_singleton,cnt,if_neg (fun h => by have := e2_of_col h;rw [he'] at this;contradiction),
      if_neg (fun h => noUpgrade he' h.1),hh,sumN_single hf]
    exact sf_ot ht

end Rail
end Ytosk.Inverse.Index
