import Inverse.IndexTower

/-! # Two markers sharing their row-one parent -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k : Nat}

theorem children_between (hd : entry M 0 q + 1 = d) (hl : q < t)
    (hi : t ≤ M.length) (hs : t < M.length → entry M 0 t < d)
    (hf : q+1 < t → entry M 0 (q+1) = d)
    (hm : ∀ i, q < i → i < t → d ≤ entry M 0 i) :
    i ∈ children M q ↔ q < i ∧ i < t ∧ entry M 0 i = d := by
  rw [mem_children_iff,par0_spec]
  constructor
  · rintro ⟨h,hq,hu,hp⟩
    have ht : i < t := by
      by_contra! he
      have := hs (by omega)
      rcases he.eq_or_lt with rfl|hh
      · omega
      have := hp t hl hh;omega
    refine ⟨hq,ht,?_⟩
    rcases (show q+1 ≤ i by omega).eq_or_lt with rfl|hh
    · exact hf ht
    have := hp _ (by omega : q < q+1) hh
    have := hf (by omega);omega
  rintro ⟨h,h',he⟩
  exact ⟨by omega,h,by omega,fun j hj hj' => he.symm ▸ hm j hj (by omega)⟩

structure Tag (M : Mat) (p q j : Nat) (L : List (Mat × T)) (ρ : Valn) (tail : List Nat) : Prop where
  lt : q < M.length
  atCol : col M q = (j*2+1,j+1,1)
  parent : par M 1 q = some p
  view : BandView M (q+1) (j*2+2) (j+1) L ρ
  kids : children M q = starts (q+1) L ++ tail
  extra : tail = [] ∨ ∃ r, tail = [r] ∧ entry M 2 r = 0

theorem tag_kids (h : BandView M (q+1) (j*2+2) (j+1) L ρ)
    (hc : col M q = (j*2+1,j+1,1)) (hr : r = q+1+(pieces L).length)
    (hi : r ≤ t) (ht : t ≤ M.length)
    (hs : t < M.length → entry M 0 t < j*2+2)
    (he : r < t → entry M 0 r = j*2+2)
    (hh : ∀ i, r < i → i < t → j*2+2 < entry M 0 i) :
    children M q = starts (q+1) L ++ (if r < t then [r] else []) := by
  have h0 (hl : q+1 < t) : entry M 0 (q+1) = j*2+2 := by
    cases L with
    | nil =>
      rw [show pieces [] = [] from rfl,List.length_nil,Nat.add_zero] at hr
      subst r;exact he hl
    | cons u l =>
      exact (h.hits _ |>.mp (by simp [starts])).2.2
  have h1 (i : Nat) (hl : q < i) (hl' : i < t) : j*2+2 ≤ entry M 0 i := by
    rcases lt_trichotomy i r with e|rfl|e
    · exact h.past _ hl (by omega)
    · exact (he hl').symm.le
    exact (hh _ e hl').le
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_append]
    refine ⟨ordered ..,by split <;> simp,?_⟩
    intro i hl k hk
    have := (h.hits i).mp hl
    split at hk
    · simp at hk;omega
    contradiction
  intro i
  rw [children_between (by rw [e0_of_col hc]) (by omega) ht hs h0 h1,List.mem_append,h.hits]
  constructor
  · rintro ⟨hl,hg,hu⟩
    rcases lt_trichotomy i r with e|rfl|e
    · exact .inl ⟨hl,by omega,hu⟩
    · exact .inr (by simp [hg])
    exact ((hh _ e hg).ne' hu).elim
  rintro (⟨hl,hg,hu⟩|hu)
  · exact ⟨hl,by omega,hu⟩
  split at hu
  · rename_i hl
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨by omega,hl,he hl⟩
  contradiction

namespace Tag
variable {tail : List Nat} (h : Tag M p q j L ρ tail)
include h

theorem bump (hi : i ∈ starts (q+1) L) : col M i = Ytosk.bump M q := by
  rw [h.view.cols _ hi,Ytosk.bump,e0_of_col h.atCol,e1_of_col h.atCol]

theorem zeros : ∀ u ∈ (starts (q+1) L).map (cnt M ρ q), u = z := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  rw [cnt,if_pos (h.bump hi)]

theorem subscript (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hd : Placed 0 L) : ρ.v q = add a (unit L) := by
  rw [(hc _ h.lt).2,vRhs,e1_of_col h.atCol,e2_of_col h.atCol,if_neg (Nat.succ_ne_zero _),
    if_neg one_ne_zero,h.parent,vOpt,hv,h.kids,List.map_append]
  have hh : (starts (q+1) L).map (bumpTerm M ρ q) = (L.map Prod.snd).map omega := by
    rw [← h.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (h.bump hi)];rfl
  rw [hh,← List.cons_append]
  have he : sumN ((one :: (L.map Prod.snd).map omega) ++ tail.map (bumpTerm M ρ q)) = arg L := by
    rcases h.extra with he|⟨r,he,hz⟩
    · rw [he,List.map_nil,List.append_nil];rfl
    have hn : col M r ≠ Ytosk.bump M q := fun h => by
      rw [e2_of_col h] at hz;contradiction
    rw [he,List.map_singleton,bumpTerm,if_neg hn,sumN_snoc,add_z_right]
    exact sf_ot hd.arg_small.1.ot
  rw [he]
  exact sf_ot (isOT_add ha (single hd).1)

end Tag
end Ytosk.Inverse.Index
