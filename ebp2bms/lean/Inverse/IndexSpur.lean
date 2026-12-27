import Inverse.IndexRung

/-! # A horizontal row with a final plain column attached at an earlier depth -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k m l : Nat} {x y : T}


def onRow (p r : Nat) : Nat → Nat
  | 0 => p+1
  | k+1 => r+k

def suffixAt (d k n i l : Nat) := rail d k (n+1) ++ [(d+i,l,0)]

structure Spur (M : Mat) (p r j n i l : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  start : r = p+1+1+(pieces L).length
  len : M.length = r+n+2
  depth : i ≤ n+1
  low : l ≤ j+1
  root : col M p = (j*2,j,0)
  mark : col M (p+1) = (j*2+1,j+1,1)
  view : BandView M (p+1+1) (j*2+2) (j+1) L ρ
  atCol : ∀ k ≤ n, col M (r+k) = (j*2+2+k,j+1,0)
  tip : col M (r+n+1) = (j*2+2+i,l,0)

theorem spur (he : M = P ++ block j L ++ suffixAt (j*2+2) (j+1) n i l)
    (hi : i ≤ n+1) (hl : l ≤ j+1) (hd : Placed 0 L) (hc : Cons M ρ) :
    Spur M P.length (P ++ block j L).length j n i l L ρ := by
  refine ⟨by simp [block_len,Layers.size,span];omega,by simp [he,suffixAt];omega,hi,hl,?_,?_,?_,?_,?_⟩
  · rw [he,List.append_assoc,part_eq];exact Blocks.col_right _ _ 0
  · rw [he,List.append_assoc,part_eq,Blocks.col_right];rfl
  · let A := P ++ [(j*2,j,0)]
    rw [show P.length+1 = A.length by simp [A]]
    refine band_after (Q := suffixAt (j*2+2) (j+1) n i l) ?_ hd.1 hc ?_
    · simp [he,A,part_eq,tailBlock]
    intro;rw [suffixAt,rail_head];rfl
  · intro k hk
    rw [he,Blocks.col_right,suffixAt,← col_take _ (show k < (rail (j*2+2) (j+1) (n+1)).length by simp;omega),
      List.take_left,rail_col (by omega)]
  rw [he,show (P ++ block j L).length+n+1 = (P ++ block j L).length+(n+1) by omega,
    Blocks.col_right,suffixAt]
  simpa only [rail_len,Nat.add_zero] using Blocks.col_right (rail (j*2+2) (j+1) (n+1)) [(j*2+2+i,l,0)] 0

namespace Spur
variable (h : Spur M p r j n i l L ρ)
include h

theorem row_high (hk : p+1 < k) (ht : k < M.length) : j*2+2 ≤ entry M 0 k := by
  have := h.start
  have := h.len
  by_cases he : k < r
  · exact h.view.past k hk (by omega)
  by_cases hu : k = r+n+1
  · rw [hu,e0_of_col h.tip];omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  rw [e0_of_col (h.atCol k (by omega))];omega

theorem roots : children M p = [p+1] := by
  have := h.start
  have := h.len
  apply children_eq_of (by simp)
  intro k
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hk,hp⟩
    obtain ⟨hl,_,hh⟩ := (par0_spec M).mp hp
    by_contra hn
    have he := hh (p+1) (by omega) (by omega)
    rw [e0_of_col h.mark] at he
    have := h.row_high (by omega) hk;omega
  rintro rfl
  exact ⟨by omega,(par0_spec _).mpr ⟨by omega,by rw [e0_of_col h.root,e0_of_col h.mark];omega,by intros;omega⟩⟩

theorem tag_kids_eq : children M (p+1) = starts (p+1+1) L ++ [r] ++
    (if i = 0 then [r+n+1] else []) := by
  have := h.start
  have := h.len
  have h0 (he : p+1+1 < M.length) : entry M 0 (p+1+1) = j*2+2 := by
    by_cases hr : p+1+1 < r
    · have hk := h.view
      cases L with
      | nil => simp [pieces] at *;omega
      | cons w => exact ((hk.hits _).mp (by simp [starts])).2.2
    rw [show p+1+1 = r by omega];exact e0_of_col (h.atCol 0 (Nat.zero_le _))
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · simp only [List.pairwise_append,List.pairwise_singleton,ordered,List.mem_append,List.mem_singleton]
    have hu (t : Nat) (ht : t ∈ starts (p+1+1) L) : t < r := by have := (h.view.hits _).mp ht;omega
    refine ⟨⟨trivial,trivial,fun t ht _ he => he.symm ▸ hu t ht⟩,by split <;> simp,?_⟩
    intro t ht k hk
    have hl : t ≤ r := ht.elim (fun h => (hu t h).le) (fun h => h.le)
    split at hk <;> simp at hk
    omega
  intro k
  rw [children_between (by rw [e0_of_col h.mark]) (by omega) le_rfl (by omega) h0
    (fun _ => h.row_high),List.mem_append,List.mem_append,h.view.hits,List.mem_singleton]
  by_cases he : k < r
  · split <;> simp <;> omega
  by_cases ht : k = r+n+1
  · rw [ht,e0_of_col h.tip]
    split <;> simp <;> omega
  by_cases hl : k < M.length
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    rw [e0_of_col (h.atCol k (by omega))]
    split <;> simp <;> omega
  split <;> simp <;> omega

theorem base : par M 0 r = some (p+1) :=
  (mem_children_iff.mp (by rw [h.tag_kids_eq];simp : r ∈ children M (p+1))).2

theorem tag : par M 0 (p+1) = some p := (mem_children_iff.mp (by rw [h.roots];simp)).2

theorem mark_one : par M 1 (p+1) = some p := by
  rw [par,h.tag,climb,if_pos (by simp [e1_of_col h.root,e1_of_col h.mark])]

theorem tip_parent : par M 0 (r+n+1) = some (onRow p r i) := by
  cases i with
  | zero => exact (mem_children_iff.mp (by rw [onRow,h.tag_kids_eq];simp)).2
  | succ i =>
    have := h.depth
    rw [onRow,par0_spec,e0_of_col h.tip,e0_of_col (h.atCol i (by omega))]
    refine ⟨by omega,by omega,?_⟩
    intro k hk hk'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ k)
    rw [e0_of_col (h.atCol k (by omega))];omega

theorem north (hi : k < n) : par M 0 (r+k+1) = some (r+k) := by
  rw [par0_spec,e0_of_col (h.atCol k hi.le),Nat.add_assoc r,e0_of_col (h.atCol (k+1) hi)]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem first (hm : par M 1 r = some m) (hi : k ≤ n) : par M 1 (r+k) = some m := by
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [← Nat.add_assoc,par,h.north hi,climb,if_neg (by
      rw [decide_eq_true_eq,Nat.add_assoc r,e1_of_col (h.atCol k (by omega)),e1_of_col (h.atCol _ hi)];omega)]
    have hh := ih (by omega)
    rw [par] at hh
    rw [Nat.add_assoc r,e1_of_col (h.atCol _ hi)]
    rw [e1_of_col (h.atCol k (by omega))] at hh
    exact hh

theorem skip {test : Nat → Bool} (ht : ∀ t < n, test (r+t) = false) (hi : k ≤ n) :
    climb (par M 0) test (r+k+1) (par M 0 (r+k)) =
      climb (par M 0) test (r+1) (par M 0 r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,h.north hi,climb,ht _ hi,if_neg (by decide : ¬false = true)]
    exact ih (by omega)


theorem row_kids (hk : k ≤ n) :
    children M (r+k) = (if k < n then [r+k+1] else []) ++ (if i = k+1 then [r+n+1] else []) := by
  have := h.len
  have := h.start
  have hd := h.depth
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (by split <;> split <;> simp;omega)
  intro t
  rw [mem_children_iff,List.mem_append]
  by_cases he : t = r+n+1
  · rw [he,h.tip_parent,Option.some.injEq]
    cases i <;> rw [onRow] <;> split <;> split <;> simp <;> omega
  constructor
  · rintro ⟨hl,hp⟩
    have hu := par_lt _ _ _ _ hp
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r+1 ≤ t)
    rw [show r+1+q = r+q+1 by omega,h.north (by omega),Option.some.injEq] at hp
    left;rw [if_pos (by omega),List.mem_singleton];omega
  rintro (hh|hh)
  · split at hh <;> simp at hh
    rw [hh];exact ⟨by omega,h.north (by omega)⟩
  split at hh <;> simp at hh
  contradiction

theorem rail_one (hk : k ≤ n) : par M 1 (r+k) = some p := by
  apply h.first _ hk
  have h0 : col M r = (j*2+2,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have hp := h.tag
  have hr := par_lt _ _ _ _ h.base
  rw [par,h.base,climb,e1_of_col h0,e1_of_col h.mark,if_neg (by simp),hp]
  cases r with
  | zero => omega
  | succ => rw [climb,e1_of_col h.root,if_pos (by simp)]

theorem upgrade (hk : k ≤ n) : upg M (r+k) = some (p+1) := by
  have he : entry M 2 (r+k+1) = 0 ∧ j*2+1 < entry M 0 (r+k+1) := by
    rcases hk.eq_or_lt with rfl|hk
    · simp [e0_of_col h.tip,e2_of_col h.tip];omega
    rw [Nat.add_assoc,e0_of_col (h.atCol _ hk),e2_of_col (h.atCol _ hk)]
    exact ⟨rfl,by omega⟩
  rw [upg,e1_of_col (h.atCol k hk),e2_of_col (h.atCol k hk),if_neg (by have := h.len;omega),
    h.rail_one hk]
  simp only [e0_of_col h.root,e2_of_col h.root]
  rw [if_neg (fun hc => by have hi := e2_of_col hc.2;rw [he.1] at hi;contradiction),
    h.skip _ hk,h.base,climb]
  · simp [h.mark_one,h.mark,e0_of_col h.mark,he.2]
  intro t ht
  simp [h.atCol _ ht.le]

theorem bump_at (hk : k ∈ starts (p+1+1) L) : col M k = bump M (p+1) := by
  rw [h.view.cols _ hk,bump,e0_of_col h.mark,e1_of_col h.mark]

theorem subscript (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hd : Placed 0 L) : ρ.v (p+1) = add a (unit L) := by
  have hr : col M r = (j*2+2,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have hl := h.len
  have hb := h.start
  rw [(hc _ (by omega : p+1 < M.length)).2,vRhs,e1_of_col h.mark,e2_of_col h.mark,
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,h.mark_one,vOpt,hv,h.tag_kids_eq,
    List.map_append,List.map_append]
  have hh : (starts (p+1+1) L).map (bumpTerm M ρ (p+1)) = (L.map Prod.snd).map omega := by
    rw [← h.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (h.bump_at hi)];rfl
  have hz : col M r ≠ bump M (p+1) := by rw [hr,bump];simp
  have hz' : col M (r+n+1) ≠ bump M (p+1) := by rw [h.tip,bump];simp
  rw [hh,← List.cons_append,← List.cons_append]
  have ho := hd.arg_small.1.ot
  split <;> simp only [List.map_singleton,List.map_nil,List.append_nil,bumpTerm,if_neg hz,
    if_neg hz',sumN_snoc,add_z_right,show sumN (one :: (L.map Prod.snd).map omega) = arg L from rfl,
    sf_ot ho] <;> exact sf_ot (isOT_add ha (single hd).1)

theorem rail_subscript (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hd : Placed 0 L) (hk : k ≤ n) : ρ.v (r+k) = add a (unit L) := by
  have ht : last (add a (unit L)) = unit L := by
    obtain ⟨x,y,e⟩ := (single hd).2
    rw [e,last_add]
  rw [(hc _ (by have := h.len;omega : r+k < M.length)).2,vRhs,e1_of_col (h.atCol k hk),
    e2_of_col (h.atCol k hk),if_neg (Nat.succ_ne_zero _),if_pos rfl,h.rail_one hk,vOpt,hv,h.upgrade hk]
  simp only [h.subscript hc hv ha hd,ht,sf_ot (isOT_add ha (single hd).1)]

#print axioms rail_subscript
end Spur
end Ytosk.Inverse.Index

