import Inverse.OmegaBundleTerms

/-! # Reading the siblings and all columns inspected during the search -/
namespace Ytosk.Inverse.Index.OmegaTower.Bundle
open T Forest Levels
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
open Mountain (upper upper_ge)
open Term (exbOT)

variable {n k i j r p q t m l : Nat} {M : Mat} {ρ : Valn} {x y : T}


theorem sibling_sum (hs : Principal.standard (mat n k i r)) (hc : Cons (mat n k i r) ρ)
    (hi : i ≤ n+1) :
    sumN ((siblings n k).map (cnt (mat n k i r) ρ (n+1))) = pile k := by
  have he : ∀ u ∈ siblings n k, cnt (mat n k i r) ρ (n+1) u = Lift.W := by
    intro u hu
    obtain ⟨hp,hj⟩ := mem.mp hu
    rw [Lift.clean (e2_of_col (middle hp hj)),(hc u (by simp;omega)).1,oRhs,
      label_v hs hc (by omega) hj,empty_children hi hp,List.map_nil,sumN_nil]
    rfl
  rw [List.map_congr_left he,List.map_const',show (siblings n k).length = k by simp [siblings]]
  exact sumN_replicate (show Single Lift.W from ⟨by decide,_,_,rfl⟩) _

theorem last_value (hs : Principal.standard (mat n k (i+1) r)) (hc : Cons (mat n k (i+1) r) ρ)
    (hi : i ≤ n) (hr : r ≤ 1) : ρ.o (endAt n k) = Om (natT r) := by
  have he : col (mat n k (i+1) r) (endAt n k) = (i+2,r,0) := last _ _ _ _
  have hv : ρ.v (endAt n k) = natT r := by
    rw [(hc _ (by simp : endAt n k < (mat n k (i+1) r).length)).2,vRhs,e1_of_col he]
    interval_cases r
    · rfl
    rw [if_neg (by decide),e2_of_col he,if_pos rfl,par_one hs le_rfl (e1_of_col he),vOpt,root_v hc,
      upg,if_pos (.inr (.inr (size _ _ _ _).symm))]
    rfl
  rw [(hc _ (by simp : endAt n k < (mat n k (i+1) r).length)).1,oRhs,hv,
    empty_children (by omega) (by unfold endAt;omega),List.map_nil,sumN_nil]
  exact sf_ot (Markers.tw_ot (isOT_natT _) 1)

def baseSum (n k i r j : Nat) (ρ : Valn) :=
  sumN ((if j = n+1 then siblings n k else [j+1]).map (cnt (mat n k i r) ρ j))

theorem base_sum (hs : Principal.standard (mat n k i r)) (hc : Cons (mat n k i r) ρ)
    (hi : i ≤ n+1) (h : i ≤ j+1) (hj : j ≤ n) :
    baseSum n k i r (j+1) ρ = core k (n-j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [baseSum,if_pos rfl,sibling_sum hs hc hi,Nat.sub_self];rfl
  | of_succ j hj ih =>
    have hh : j+2 < endAt n k := by unfold endAt;omega
    have hv : ρ.o (j+2) = core k (n-j) := by
      rw [(hc _ (by simp;omega : j+2 < (mat n k i r).length)).1,oRhs,
        label_v hs hc (by omega) hh,kids hi (by omega : j+2 ≤ n+1),if_neg (by omega : ¬ j+2 = i),
        List.append_nil]
      rw [show sumN _ = core k (n-(j+1)) from ih (by omega)]
      rw [show n-j = n-(j+1)+1 by omega]
      exact sf_ot (isOT_arg (core_ready k (n-(j+1))).ot)
    rw [baseSum,if_neg (by omega),List.map_singleton,
      Lift.clean ((labels (by omega) hh).2.trans (if_neg (by omega))),hv,sumN_single (core_ready k _).valid]

theorem read_at (hs : Principal.standard (mat n k (i+1) r)) (hc : Cons (mat n k (i+1) r) ρ)
    (hi : i ≤ n) (hr : r ≤ 1) : ρ.o (i+1) = upper (capArg k (n-i) r) := by
  have ho := cap_ready k (n-i) hr
  have he : col (mat n k (i+1) r) (endAt n k) = (i+2,r,0) := last _ _ _ _
  rw [(hc _ (by simp [endAt];omega : i+1 < (mat n k (i+1) r).length)).1,oRhs,
    label_v hs hc (by omega) (by unfold endAt;omega),kids (by omega) (by omega : i+1 ≤ n+1),
    if_pos rfl,List.map_append,List.map_singleton,Lift.clean (e2_of_col he),last_value hs hc hi hr,sumN_snoc]
  have hh := base_sum hs hc (by omega) le_rfl hi
  unfold baseSum at hh
  rw [hh,add_eq_app ho.valid,← capArg,sf_ot ho.valid]
  exact sf_ot (isOT_arg ho.ot)


theorem first_count (hi : i ≤ n+1) (hx : 0 < i ∨ 0 < k) :
    cnt (mat n k i r) ρ 0 1 = ρ.o 1 := by
  let C := mat n k i r
  have hn : children C 1 ≠ [] := by
    unfold C;rw [kids hi (by omega : 1 ≤ n+1)]
    by_cases h : n = 0
    · subst n
      rcases hx with h|h
      · rw [if_pos (by omega : 1 = i)];simp
      simp [siblings,h.ne']
    rw [if_neg (by omega : ¬ 1 = n+1)];simp
  have he : topped C 1 = false := by
    rw [topped,List.getLast?_eq_some_getLast hn]
    have hm := List.getLast_mem hn
    obtain ⟨hl,hp⟩ := mem_children_iff.mp hm
    have ht := par_lt _ _ _ _ hp
    generalize (children C 1).getLast hn = u at *
    rw [show C.length = endAt n k + 1 from size _ _ _ _] at hl
    have hh : col C u ≠ bump C 1 := by
      intro h
      rcases (show u ≤ endAt n k by omega).eq_or_lt with rfl|hu
      · unfold C at h
        rw [last,show bump (mat n k i r) 1 = (2,1,1) from rfl] at h
        cases i <;> simp [mark] at h
      have := e2_of_col h
      unfold C at this
      rw [(labels (by omega) hu).2,if_neg (by omega)] at this;contradiction
    simp [hh]
  change cnt C ρ 0 1 = _
  rw [cnt,if_neg (by exact (by decide : (1,1,1) ≠ (1,0,1))),if_neg (by simp [he])]

theorem atomic (n k i r : Nat) : Atomic (mat n k i r) := by
  refine ⟨List.length_pos_iff.mp (by simp),?_⟩
  intro j hj hl
  rw [size] at hl
  rcases (show j ≤ endAt n k by omega).eq_or_lt with rfl|h
  · rw [e0_of_col (last _ _ _ _)];cases i <;> exact Nat.zero_lt_succ _
  by_cases hu : j ≤ n+1
  · rwa [dep hu]
  rw [e0_of_col (middle (by omega) h)];omega

theorem root_read (hs : Principal.standard (mat n k i r)) (hc : Cons (mat n k i r) ρ)
    (hi : i ≤ n+1) (hx : 0 < i ∨ 0 < k) (hv : ρ.o 1 = x) (ho : isOT (psi z x z) = true) :
    evaluate (mat n k i r) = psi z x z := by
  have he : ρ.o 0 = psi z x z := by
    rw [(hc _ (by simp : 0 < (mat n k i r).length)).1,oRhs,root_v hc,kids hi (Nat.zero_le _),
      if_neg (by omega : ¬ 0 = n+1),List.map_append,List.map_singleton,first_count hi hx,hv]
    have hu := isOT_arg ho
    by_cases h : i = 0
    · subst i
      have hk := hx.resolve_left (by omega)
      have hm : cnt (mat n k 0 r) ρ 0 (endAt n k) = z := by
        have ht : topped (mat n k 0 r) (endAt n k) = true := by
          rw [topped,empty_children (by omega) (by unfold endAt;omega)];rfl
        have hg : isUpg (mat n k 0 r) (endAt n k) = true := by
          rw [isUpg,List.any_eq_true]
          refine ⟨endAt n k-1,List.mem_range.mpr (by simp),?_⟩
          simp [path hs (by unfold endAt;omega : 1 < endAt n k-1) (by unfold endAt;omega)
            ⟨by unfold endAt;omega,rfl⟩]
        rw [cnt];split
        · rfl
        rw [if_pos ⟨hg,ht⟩]
      rw [if_pos rfl,List.map_singleton,hm,sumN_snoc,sumN_single hu,add_z_right,sf_ot hu,sf_ot ho]
    rw [if_neg (Ne.symm h),List.map_nil,List.append_nil,sumN_single hu,sf_ot ho]
  exact ((Forest.atom hc (atomic _ _ _ _) hs.1 hs.2 (by rw [he];exact ho)).value hs.1 hs.2).trans he

theorem cap_eval (hs : Principal.standard (mat n k (i+1) r)) (hi : i ≤ n) (hr : r ≤ 1) :
    evaluate (mat n k (i+1) r) = cappedValue n k i r := by
  have hc := consistent hs.1 hs.2
  apply root_read hs hc (by omega) (.inl (by omega)) _ (capped_ot n k i hr)
  suffices ∀ j ≤ i, (valuation (mat n k (i+1) r)).o (j+1) =
      tower wT (capArg k (n-i) r) (i-j+1) from by simpa using this 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => rw [Nat.sub_self];exact read_at hs hc hi hr
  | of_succ j hj ih =>
    have hh : j+2 < endAt n k := by unfold endAt;omega
    have he := (isOT_arg ((cap_ready k (n-i) hr).tower (i-j)).ot)
    rw [(hc _ (by simp [endAt];omega : j+1 < (mat n k (i+1) r).length)).1,oRhs,
      label_v hs hc (by omega) (by omega),kids (by omega) (by omega : j+1 ≤ n+1),
      if_neg (by omega : ¬ j+1 = n+1),if_neg (by omega : ¬ j+1 = i+1),List.append_nil,
      List.map_singleton,Lift.clean ((labels (by omega) hh).2.trans (if_neg (by omega))),
      ih,show i-(j+1)+1 = i-j by omega,sumN_single (isOT_arg he)]
    exact sf_ot he

theorem tag_eval (hs : Principal.standard (mat n k 0 r)) (hk : 0 < k) :
    evaluate (mat n k 0 r) = tagValue n k := by
  have hc := consistent hs.1 hs.2
  apply root_read hs hc (by omega) (.inr hk) _ (tag_ot n k)
  rw [(hc _ (by simp [endAt] : 1 < (mat n k 0 r).length)).1,oRhs,
    label_v hs hc (by omega) (by unfold endAt;omega),kids (by omega) (by omega : 1 ≤ n+1),
    if_neg (by decide : ¬ (1:Nat) = 0),List.append_nil]
  have he := base_sum hs hc (by omega) (by omega : 0 ≤ 0+1) (Nat.zero_le n)
  unfold baseSum at he
  rw [he];exact sf_ot (isOT_arg (tag_ot n k))


#print axioms cap_eval
#print axioms tag_eval
end Ytosk.Inverse.Index.OmegaTower.Bundle

