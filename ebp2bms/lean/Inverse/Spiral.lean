import Inverse.Iterate

/-! # Subscripts and values in the expansion of a terminal (211) -/
namespace Ytosk.Inverse.Layers
open T Groups Markers Forest
open Third (offset span)
variable {M : Mat} {k m j q i p t a : Nat} {L : List (Mat × T)} {ρ : Valn}

theorem zero_prefix {l : List T} (h : ∀ u ∈ l, u = z) (r : List T) :
    sumN (l ++ r) = sumN r := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [h t (by simp),List.cons_append]
    exact ih (fun u hu => h u (by simp [hu]))

namespace Layer
variable (b : Layer M k p j L ρ) (d : Placed k L) (hc : Cons M ρ) (hv : ρ.v p = base L j)
include b

theorem zeros : ∀ u ∈ (starts (p+span k) L).map (cnt M ρ (offset p k)), u = z := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  rw [cnt,if_pos (b.bump hi)]

theorem tail_arg (hl : ¬ p+size k L < M.length) :
    sumN ((children M (offset p k)).map (cnt M ρ (offset p k))) = z := by
  rw [b.last_kids,if_neg hl,List.map_append,zero_prefix b.zeros]
  rfl

theorem topped_last (hl : ¬ p+size k L < M.length) : topped M (offset p k) = true := by
  rw [topped,b.last_kids,if_neg hl,List.append_nil]
  split
  · rfl
  rename_i he
  simp [b.bump (List.mem_of_getLast? he)]

include d hc hv

theorem final_sub : ρ.v (offset p k) = base L (j+1) := by
  rw [(hc _ (b.limit le_rfl)).2,vRhs,e1_of_col (b.acol le_rfl),e2_of_col (b.acol le_rfl),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA le_rfl,vOpt,hv,b.last_kids,
    List.map_append]
  have hh : (starts (p+span k) L).map (bumpTerm M ρ (offset p k)) =
      (L.map Prod.snd).map omega := by
    rw [← b.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (b.bump hi)]; rfl
  rw [hh,← List.cons_append]
  have he : sumN ((one :: (L.map Prod.snd).map omega) ++
      (if p+size k L < M.length then [p+size k L] else []).map
        (bumpTerm M ρ (offset p k))) = arg L := by
    split
    · rename_i hl
      have hn : col M (p+size k L) ≠ Ytosk.bump M (offset p k) := by
        rw [b.edge hl,Ytosk.bump]; simp
      rw [List.map_singleton,bumpTerm,if_neg hn,sumN_snoc,add_z_right]
      exact sf_ot d.arg_small.1.ot
    rw [List.map_nil,List.append_nil]; rfl
  rw [he]
  change sf (add (base L j) (unit L)) = _
  rw [add_base d,sf_ot (base_ot d _)]

omit d in
theorem diagonal (hi : i < k) {x : T} (ho : isOT x = true) (ha : add (base L j) (last x) = x)
    (he : ρ.v (offset p (i+1)) = x) :
    ρ.o (offset p i+2) = psi x z z := by
  have hl : offset p i+2 < M.length := by
    have := b.limit (show i+1 ≤ k from hi)
    unfold offset at *; omega
  have hp : par M 1 (offset p i+2) = some p := by
    rw [offset,Nat.add_assoc p]
    apply b.parOne (by omega) (by unfold span; omega)
  have hd : ρ.v (offset p i+2) = x := by
    rw [(hc _ hl).2,vRhs,e1_of_col (b.dcol hi),e2_of_col (b.dcol hi),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv,b.upgradeD hi]
    simp only [he,ha,sf_ot ho]
  rw [(hc _ hl).1,oRhs,hd,b.kidsD hi,List.map_nil,sumN_nil]
  exact sf_ot (tw_ot ho 1)

theorem advance (hi : i < k) (r : Nat) (he : ρ.v (offset p (i+1)) = tw (base L (j+1)) r) :
    ρ.v (offset p i) = high L r (j+1) := by
  have ha : add (base L j) (last (tw (base L (j+1)) r)) = tw (base L (j+1)) r := by
    cases r with
    | zero => rw [tw,last_base d,add_base d]
    | succ r => exact absorb d r j
  have hd : ρ.o (offset p i+2) = high L r (j+1) :=
    b.diagonal hc hv hi (tw_ot (base_ot d _) _) ha he
  have hs : Single (high L r (j+1)) := ⟨high_ot d _ _,⟨_,_,rfl⟩⟩
  rw [(hc _ (b.limit hi.le)).2,vRhs,e1_of_col (b.acol hi.le),e2_of_col (b.acol hi.le),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA hi.le,vOpt,hv,b.kids hi,List.map_singleton,bumpTerm,if_pos (b.bumpA hi),b.kidsB hi,List.map_singleton,
    hd,sumN_single hs.1,high_fixed d,sumN_one_cons_gt hs ((by decide : one < Om one).trans
      (high_gt d _ _)),sumN_single hs.1,high_fixed d,absorb d,sf_ot hs.1]

theorem sub {r : Nat} (hi : i+r = k) : ρ.v (offset p i) = tw (base L (j+1)) r := by
  induction r generalizing i with
  | zero =>
    rw [show i = k by omega]; exact b.final_sub d hc hv
  | succ r ih => exact b.advance d hc hv (by omega) r (ih (by omega))

theorem front (hk : 0 < k) : ρ.o (offset p 0) = high L k (j+1) := by
  rw [(hc _ (b.limit (Nat.zero_le k))).1,oRhs,b.sub d hc hv (Nat.zero_add k),
    b.kids hk,List.map_singleton,cnt,if_pos (b.bumpA hk),
    sumN_single rfl]
  exact sf_ot (high_ot d _ _)

end Layer

namespace Outline
variable (h : Outline M k m L) (d : Placed k L) (hc : Cons M ρ)
include h d hc

theorem subscript (hj : j < m) : ρ.v (start k L j) = base L j := by
  induction j with
  | zero =>
    rw [(hc _ (h.block d.1 hc hj).root_lt).2,vRhs,e1_of_col (h.head hj),if_pos rfl]; rfl
  | succ j ih =>
    have hj' : j < m := by omega
    have b := h.block d.1 hc hj'
    have hp : par M 1 (start k L (j+1)) = some (start k L j) := by
      rw [start_succ]
      have hl := (h.block d.1 hc hj).root_lt
      rw [start_succ] at hl
      exact b.extra_one (by unfold size; omega) hl (e0_of_col (b.edge hl)) (e1_of_col (b.edge hl))
    rw [(hc _ (h.block d.1 hc hj).root_lt).2,vRhs,e1_of_col (h.head hj),e2_of_col (h.head hj),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,ih hj',h.edge d.1 hc hj]
    simp only [b.final_sub d hc (ih hj'),last_base d,add_base d,sf_ot (base_ot d _)]

theorem erase (hj : j < m) (hi : 0 < i) (hl : i < k) (τ : Valn) :
    cnt M τ (start k L j) (offset (start k L j) i) = z := by
  have b := h.block d.1 hc hj
  have hu : isUpg M (offset (start k L j) i) = true := by
    cases i with
    | zero => omega
    | succ i => exact b.upgraded (by omega)
  have ht : topped M (offset (start k L j) i) = true := by
    rw [topped,b.kids hl]
    simp [b.bumpA hl]
  simp [cnt,hu,ht]

theorem first_cnt (hj : j < m) (hn : 0 < k ∨ j+1 = m) (τ : Valn) :
    cnt M τ (start k L j) (offset (start k L j) 0) = τ.o (offset (start k L j) 0) := by
  have he : col M (offset (start k L j) 0) ≠ bump M (start k L j) := by
    rw [(h.block d.1 hc hj).acol (Nat.zero_le k),bump,e1_of_col (h.head hj)]; simp
  rw [cnt,if_neg he,if_neg (fun g => h.clearFirst d.1 hc hj hn g.1)]

theorem leaf (hj : j+1 = m) :
    ρ.o (offset (start k L j) 0) = high L k m := by
  have hj' : j < m := by omega
  have b := h.block d.1 hc hj'
  by_cases hk : 0 < k
  · rw [b.front d hc (h.subscript d hc hj') hk,hj]
  have he : ¬ start k L j + size k L < M.length := by
    rw [← start_succ,hj,h.len]; exact lt_irrefl _
  rw [show 0 = k by omega,(hc _ (b.limit le_rfl)).1,oRhs,
    b.final_sub d hc (h.subscript d hc hj'),b.tail_arg he,hj]
  rw [show k = 0 by omega]; exact sf_ot (high_ot d 0 m)

theorem bottom (hj : j+1 = m) : ρ.o (start k L j) = out L k m j := by
  have hj' : j < m := by omega
  have b := h.block d.1 hc hj'
  rw [(hc _ b.root_lt).1,oRhs,h.subscript d hc hj',b.roots,List.range_succ_eq_map,
    List.map_cons,List.map_cons,h.first_cnt d hc hj' (.inr hj),h.leaf d hc hj]
  rw [sumN_cons_zeros (high_ot d k m) ?_]
  · exact sf_ot (out_ot d _ _)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have := List.mem_range.mp hi
  by_cases he : i+1 < k
  · exact h.erase d hc hj' (by omega) he ρ
  have hq : topped M (offset (start k L j) k) = true := by
    apply b.topped_last; rw [← start_succ,h.len,hj]; exact lt_irrefl _
  rw [show i.succ = k by omega]
  have hu : isUpg M (offset (start k L j) k) = true := by
    simpa [show i+1 = k by omega] using b.upgraded this
  simp [cnt,hu,hq]

theorem tip (hj : j+1 < m) (he : ρ.o (start k L (j+1)) = out L k m (j+1)) :
    cnt M ρ (start k L j) (offset (start k L j) k) = out L k m (j+1) := by
  have hj' : j < m := by omega
  have b := h.block d.1 hc hj'
  have h₁ : col M (offset (start k L j) k) ≠ bump M (start k L j) := by
    rw [b.acol le_rfl,bump,e1_of_col (h.head hj')]; simp
  have h₂ : col M (start k L (j+1)) ≠ bump M (offset (start k L j) k) := by
    rw [h.head hj,bump]; simp
  have hk : children M (offset (start k L j) k) =
      starts (start k L j+span k) L ++ [start k L (j+1)] := by
    rw [b.last_kids,← start_succ,if_pos (h.root_lt hj)]
  have ht : topped M (offset (start k L j) k) = false := by rw [topped,hk]; simp [h₂]
  rw [cnt,if_neg h₁,if_neg (by simp [ht]),(hc _ (b.limit le_rfl)).1,oRhs,
    b.final_sub d hc (h.subscript d hc hj'),hk,List.map_append,zero_prefix b.zeros,List.map_singleton,cnt,if_neg h₂,
    if_neg (fun g => h.clearRoot hj g.1),he,sumN_single (out_ot d _ _)]
  exact compress d le_rfl hj


theorem ascend (hj : j+1 < m) (he : ρ.o (start k L (j+1)) = out L k m (j+1)) :
    ρ.o (start k L j) = out L k m j := by
  have hj' : j < m := by omega
  have b := h.block d.1 hc hj'
  have hv := h.subscript d hc hj'
  rw [(hc _ b.root_lt).1,oRhs,hv,b.roots,List.range_succ,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,h.tip d hc hj he]
  cases k with
  | zero =>
    rw [List.range_zero,List.map_nil,List.map_nil,List.nil_append,sumN_single (out_ot d _ _)]
    exact compress d (Nat.le_succ _) hj
  | succ k =>
    have hs : sumN (((List.range (k+1)).map (offset (start (k+1) L j))).map
        (cnt M ρ (start (k+1) L j))) = high L (k+1) (j+1) := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_cons,
        h.first_cnt d hc hj' (.inl (by omega)),b.front d hc hv (by omega)]
      apply sumN_cons_zeros (high_ot d _ _)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact h.erase d hc hj' (by omega) (Nat.succ_lt_succ (List.mem_range.mp hi)) ρ
    unfold sumN at hs ⊢
    rw [List.foldl_append,hs,List.foldl_cons,List.foldl_nil,
      sf_ot (isOT_add (high_ot d _ _) (out_ot d _ _))]
    exact combine d hj

theorem evaluate_block {j : Nat} (hj : j < m) : ρ.o (start k L j) = out L k m j := by
  by_cases he : j+1 = m
  · exact h.bottom d hc he
  exact h.ascend d hc (by omega) (evaluate_block (j := j+1) (by omega))
termination_by m-j

end Outline

variable {D : trio.State}

theorem child (d : Placed k L) (hs : Std (cap k L)) (hn : cap k L ≠ SRO) (m : Nat) :
    evaluate (expand (cap k L) (m+1)) = F k (base L (m+1)) := by
  have h := outline d.1 (consistent hs hn) (m+1)
  have hc := consistent (.exp (m+1) hs) (expand_ne_SRO hs _)
  have he := h.evaluate_block d hc (Nat.zero_lt_succ m)
  rw [start_zero] at he
  have hr : (valuation (expand (cap k L) (m+1))).o 0 = F k (base L (m+1)) := he
  have ha := Forest.atom hc (h.atomic d.1 hc (by omega)) (.exp _ hs) (expand_ne_SRO hs _)
    (by rw [hr]; exact (base_valid d _).1)
  exact (ha.value (.exp _ hs) (expand_ne_SRO hs _)).trans hr

theorem snoc_data (d : Placed k L) (hs : Std (cap k L)) (hn : cap k L ≠ SRO) :
    (Forest.valuation (cap k L)).o 0 = F k (omega (app (arg L) one)) ∧
    isOT (Snoc.arg (cap k L)) = true ∧ evaluate (cap k L) = F k (omega (app (arg L) one)) := by
  have ht : Stack.Tree [] z := Stack.Tree.two (Interval.high_step 0)
  have hx : Small k z := ⟨rfl,z_lt_psi _ _ _⟩
  have he : cap k L = Groups.chain k L ++ piece [] := rfl
  have hh := Groups.snoc_data d ht hx he hs hn
  rw [node,show omega z = one by decide,add_one_eq_succ d.arg_small.1.ot] at hh
  exact hh

theorem exact_value (d : Placed k L) (hs : Std (cap k L)) (hn : cap k L ≠ SRO) (m : Nat) :
    evaluate (expand (cap k L) (m+1)) = fs (evaluate (cap k L)) (natT (m+1)) := by
  rw [child d hs hn,(snoc_data d hs hn).2.2,base_fs d]

theorem bound (d : Placed k L) (hs : Std (cap k L)) (hn : cap k L ≠ SRO) :
    Remaining.At (cap k L) := by
  have hp : z < app (arg L) one := (z_le _).trans_lt (lt_succ_self _)
  rw [Remaining.At,(snoc_data d hs hn).2.2]
  refine ⟨((next d).outer hp).outer,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [child d hs hn,base_fs d]
  exact ⟨(F_lt _ (mono d (by omega : i < i+2))).le,(base_valid d _).2⟩

theorem ready (d : Placed k L) (he : D.1 = cap k L) (ih : Forest.Earlier D) :
    Snoc.Ready D.1 := by
  have hs := D.2
  rw [he] at hs
  obtain ⟨ho,ha,_⟩ := snoc_data d hs.1 hs.2
  refine ⟨Forest.certify ih ?_ ?_ ?_,by rwa [he]⟩
  · have ht : Stack.Tree [] z := Stack.Tree.two (Interval.high_step 0)
    have hx : Small k z := ⟨rfl,z_lt_psi _ _ _⟩
    have hv : D.1 = Groups.chain k (L ++ List.replicate 1 ([],z)) := by
      rw [he]; simp [cap,chain_append,pieces,piece,TRIO.shiftr01]
    exact Groups.atomic hv (by simp) (d.copies ht hx 1).1 D.2.1 D.2.2
  · rw [he,ho]; exact ((next d).outer ((z_le _).trans_lt (lt_succ_self _))).outer
  rw [he]; exact bound d hs.1 hs.2

#print axioms exact_value
#print axioms ready
end Ytosk.Inverse.Layers
