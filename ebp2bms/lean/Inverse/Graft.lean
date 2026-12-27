import Inverse.Rank
import Inverse.Omega

/-! # Inserting a three-row suffix below the root of a single tree -/
namespace Ytosk.Inverse.Graft
open T Relation Witness Forest
open Stack (Tree Roots)
open Lift (up lastIdx up_col next0 next1)
open Googology Googology.Notation.ExBuchholz

variable {P M : Mat} {i j : Nat}

def graft (P M : Mat) := P ++ M.map up

theorem len (P M : Mat) : (graft P M).length = P.length + M.length := by
  simp [graft]

theorem pcol (hi : i < M.length) : col (graft P M) (ix P i) = up (col M i) :=
  (Blocks.col_right P (M.map up) i).trans (up_col hi)

theorem p0 (hi : i < M.length) : entry (graft P M) 0 (ix P i) = entry M 0 i + 1 :=
  congrArg Prod.fst (pcol hi)
theorem p1 (hi : i < M.length) : entry (graft P M) 1 (ix P i) = entry M 1 i :=
  congrArg (fun a => a.2.1) (pcol hi)
theorem p2 (hi : i < M.length) : entry (graft P M) 2 (ix P i) = entry M 2 i :=
  congrArg (fun a => a.2.2) (pcol hi)

theorem par0 (hi : i < M.length) :
    par (graft P M) 0 (ix P i) = some (ix P j) ↔ par M 0 i = some j := by
  rw [par0_iff _ (by rw [len,ix]; omega), par0_iff _ hi]
  exact (TRIO.nextrel0_append_right P (M.map up) j i).trans (by rw [next0])

theorem par1 (hi : i < M.length) :
    par (graft P M) 1 (ix P i) = some (ix P j) ↔ par M 1 i = some j := by
  rw [par1_iff _ (by rw [len,ix]; omega), par1_iff _ hi]
  exact (TRIO.nextrel1_append_right P (M.map up) j i).trans (by rw [next1])

theorem kids (P M : Mat) (i : Nat) :
    children (graft P M) (ix P i) = (children M i).map (fun j => ix P j) := by
  unfold ix; rw [graft, Blocks.kids]
  congr 1
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (children_sorted _ _)
  intro j
  rw [mem_children_iff, mem_children_iff, List.length_map]
  exact and_congr_right fun hj => by
    rw [par0_iff _ (by simpa), par0_iff _ hj, next0]

theorem glength : ix P i < (graft P M).length ↔ i < M.length := by
  simp [ix,len]

theorem path (hi : i < M.length) :
    ReflTransGen (StepRel (par (graft P M) 0)) (ix P j) (ix P i) ↔
    ReflTransGen (StepRel (par M 0)) j i := by
  have he : TRIO.le0 (graft P M) (ix P j) (ix P i) ↔ TRIO.le0 M j i := by
    rw [ix, ix, graft, TRIO.le0_append_right,Lift.le0]
  constructor
  · intro h
    have hle := stepRel_rtg_le _ (par_lt _ _) h
    apply (rtg_step0_iff M hi).mpr
    exact (he.mp ⟨by have := (glength (P := P)).mpr hi; omega,
      glength.mpr hi, (rtg_step0_iff _ (glength.mpr hi)).mp h⟩).2.2
  · intro h
    have hle := stepRel_rtg_le _ (par_lt _ _) h
    apply (rtg_step0_iff _ (glength.mpr hi)).mpr
    exact (he.mpr ⟨by omega,hi,(rtg_step0_iff _ hi).mp h⟩).2.2

theorem climb_iff {f g : Nat → Bool} {a b : Nat}
    (hfg : ∀ q, q < M.length → f (ix P q) = g q)
    (hi : i < M.length) (hj : j < M.length) (ha : ix P i < a) (hb : i < b) :
    climb (par (graft P M) 0) f a (some (ix P i)) = some (ix P j) ↔
      climb (par M 0) g b (some i) = some j := by
  rw [climb_chain_iff _ _ (par_lt _ _) _ _ _ ha, climb_chain_iff _ _ (par_lt _ _) _ _ _ hb,
    path hi, hfg j hj]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h q hp hl
    have := stepRel_rtg_le _ (par_lt _ _) hp
    rw [← hfg q (by omega)]
    exact h _ ((path hi).mpr hp) (ix_mono.mpr hl)
  · intro h q hp hl
    have hq : P.length ≤ q := by unfold ix at hl; omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
    have hp' := (path (P := P) (j := k) hi).mp hp
    have := stepRel_rtg_le _ (par_lt _ _) hp'
    change f (ix P k) = false
    rw [hfg k (by omega)]
    exact h _ hp' (ix_mono.mp hl)

/-- Both possible sources of an upgrade (next column and ancestor)
are preserved, including the order in which they are tested. -/
theorem upgrade_iff (h : SInvX M) (hi : i < M.length) (hj : j < M.length) :
    upg (graft P M) (ix P i) = some (ix P j) ↔ upg M i = some j := by
  by_cases hs : i+1 < M.length
  · by_cases he : entry M 1 i = 0 ∨ entry M 2 i = 1
    · simp only [upg, p1 hi, p2 hi]
      rcases he with e | e <;> simp [e]
    have hi1 : entry M 1 i ≠ 0 := fun e => he (.inl e)
    obtain ⟨m,hm⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero hi1)
    have hl := par_lt _ _ _ _ hm
    have hm' : m < M.length := by omega
    have hip : ix P i + 1 < (graft P M).length := glength.mpr hs
    have ht (q : Nat) (hq : q < M.length) :
        col (graft P M) (ix P q) =
          (entry (graft P M) 0 (ix P m)+1, entry M 1 i,
            entry (graft P M) 2 (ix P m)+1) ↔
        col M q = (entry M 0 m + 1, entry M 1 i, entry M 2 m + 1) := by
      rw [pcol hq, p0 hm', p2 hm']
      simp [Lift.up, Prod.ext_iff]
    obtain ⟨p,hp⟩ := par0_some_of (M := M) (show 0 < i by omega)
      (by rw [h.e00]; exact Nat.pos_of_ne_zero (fun e => hi1 (h.r01 i e)))
    have hpi := par_lt _ _ _ _ hp
    have he1 := not_or.mp he
    simp only [upg, p1 hi, p2 hi, if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨
      ix P i + 1 = (graft P M).length) by omega),
      if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨ i+1 = M.length) by omega),
      (par1 hi).mpr hm, hm]
    simp only [← ix_succ, par1 hs, ht _ hs]
    split
    · simp [ix_inj.eq_iff]
    rw [(par0 hi).mpr hp,hp]
    refine climb_iff ?_ (by omega) hj (by rw [ix_succ]; have := ix_mono (P := P) |>.mpr hpi; omega)
      (by omega)
    intro q hq
    simp only [par1 hq, ht _ hq, p0 hq, p0 hs, Nat.add_lt_add_iff_right]
  · constructor
    · intro hu; exact (hs (glength.mp (upg_succ_lt hu))).elim
    · intro hu; exact (hs (upg_succ_lt hu)).elim

theorem upgrade (h : SInvX M) (hi : i < M.length) :
    upg (graft P M) (ix P i) = (upg M i).map (ix P) := by
  cases hu : upg M i with
  | some j => exact (upgrade_iff h hi (upg_lt hi hu)).mpr hu
  | none =>
    cases he : upg (graft P M) (ix P i) with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,hj,_⟩ := upg_spec he
      have h1 := (upg_e12 he).1
      rw [p1 hi] at h1
      obtain ⟨p,hp⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero h1)
      rw [(par1 hi).mpr hp] at hm
      cases hm
      have hl := par_lt _ _ _ _ hj
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show P.length ≤ j by unfold ix at hl; omega)
      have e : j = ix P k := hk
      rw [e] at he
      have he' := (upgrade_iff h hi (glength.mp (upg_lt (glength.mpr hi) he))).mp he
      rw [hu] at he'; contradiction

theorem is_upgrade (h : SInvX M) (hi : i < M.length) :
    isUpg (graft P M) (ix P i) = isUpg M i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isUpg, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hu⟩
    obtain ⟨_,_,_,_,he⟩ := upg_spec hu
    have hl : P.length ≤ j := by
      by_contra hn
      have hi0 : i = 0 := by unfold ix at he; rcases he with he | ⟨_,he⟩ <;> omega
      subst i
      apply upg_ne_e2z hu
      rw [p2 hi]
      exact (z0ok_of h.r01 h.r12 0 hi h.e00).2
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    have e : j = ix P k := hk
    rw [e] at hu hj
    exact ⟨k, glength.mp hj, (upgrade_iff h (glength.mp hj) hi).mp hu⟩
  · rintro ⟨j,hj,hu⟩
    exact ⟨ix P j, glength.mpr hj, (upgrade_iff h hj hi).mpr hu⟩

theorem bump_iff (hi : i < M.length) (hj : j < M.length) :
    col (graft P M) (ix P j) = bump (graft P M) (ix P i) ↔ col M j = bump M i := by
  rw [bump, pcol hj, p0 hi, p1 hi]
  simp [up, Prod.ext_iff, bump]

theorem top_eq (hi : i < M.length) : topped (graft P M) (ix P i) = topped M i := by
  unfold topped
  rw [kids,List.getLast?_map]
  cases he : (children M i).getLast? with
  | none => rfl
  | some j => simp [bump_iff hi (mem_children (List.mem_of_getLast? he)).2]

def inside (P : Mat) (ρ : Valn) : Valn :=
  ⟨fun i => ρ.o (ix P i), fun i => ρ.v (ix P i)⟩

theorem inner {ρ : Valn} (h : SInvX M) (hc : Cons (graft P M) ρ) :
    Cons M (inside P ρ) := by
  intro i hi
  obtain ⟨ho,hv⟩ := hc (ix P i) (glength.mpr hi)
  constructor
  · rw [oRhs, kids, List.map_map] at ho
    have he : (children M i).map (cnt (graft P M) ρ (ix P i) ∘ ix P) =
        (children M i).map (cnt M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      have hl := (mem_children hj).2
      simp only [Function.comp_apply, cnt, bump_iff hi hl, is_upgrade h hl, top_eq hl, inside]
    rw [he] at ho; exact ho
  · rw [vRhs, p1 hi, p2 hi] at hv
    rw [vRhs]
    by_cases hz : entry M 1 i = 0
    · rw [if_pos hz] at hv ⊢; exact hv
    obtain ⟨m,hm⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero hz)
    rw [if_neg hz, (par1 hi).mpr hm, vOpt, upgrade h hi, kids, List.map_map] at hv
    rw [if_neg hz,hm,vOpt]
    have he : (children M i).map (bumpTerm (graft P M) ρ (ix P i) ∘ ix P) =
        (children M i).map (bumpTerm M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, bumpTerm, bump_iff hi (mem_children hj).2, kids, List.map_map]
      rfl
    rw [he] at hv
    cases hu : upg M i <;> rw [hu] at hv <;> exact hv


theorem atomic (ha : Atomic P) : Atomic (graft P M) := by
  refine ⟨by simp [graft,ha.1],?_⟩
  intro i hi h
  rw [len] at h
  by_cases hp : i < P.length
  · simpa [graft,entry,List.getD_eq_getElem?_getD,List.getElem?_append_left hp] using ha.2 _ hi hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hp)
  change 0 < entry _ 0 (ix P k)
  rw [p0 (by omega)]; omega

theorem root_par (ha : Atomic P) (hm : SInvX M) (hg : SInvX (graft P M)) (hi : i < M.length) :
    par (graft P M) 0 (ix P i) = some 0 ↔ col M i = (0,0,0) := by
  constructor
  · intro hp
    have hh := hg.r0p _ _ hp
    rw [p0 hi, hg.e00] at hh
    have he : entry M 0 i = 0 := by omega
    obtain ⟨h1,h2⟩ := (z0ok_of hm.r01 hm.r12) _ hi he
    exact Prod.ext he (Prod.ext h1 h2)
  · intro hc
    have := List.length_pos_iff.mpr ha.1
    rw [par0_spec,p0 hi,e0_of_col hc,hg.e00]
    refine ⟨by unfold ix; omega,by decide,?_⟩
    intro j hj hj'
    exact (atomic ha).2 j hj (lt_trans hj' (glength.mpr hi))

theorem previous {N : Mat} {i : Nat} (hi : 0 < i)
    (hc : entry N 0 i = 1) (he : entry N 2 i = 0) :
    upg N (i-1) = none := by
  have ht : upg (N.take (i+1)) (i-1) = upg N (i-1) := upg_take _ (by omega)
  rw [← ht]
  unfold upg
  split
  · rfl
  cases hp : par (N.take (i+1)) 1 (i-1) with
  | none => rfl
  | some m =>
    simp only
    rw [show i-1+1 = i by omega]
    rw [if_neg (fun h => by have h2 := e2_of_col h.2; rw [entry_take _ _ (by omega),he] at h2; omega)]
    cases hx : par (N.take (i+1)) 0 (i-1) with
    | none => exact climb_none _ _ _
    | some q =>
      have hq := par_lt _ _ _ _ hx
      rw [Option.eq_none_iff_forall_ne_some]
      intro a hh
      have h := ((climb_chain_iff _ _ (par_lt _ _) a i q (by omega)).mp hh).2.1
      simp only [decide_eq_true_eq] at h
      obtain ⟨_,h1,h2⟩ := h
      rw [entry_take _ _ (by omega : i < i+1),hc,e0_of_col h1] at h2
      omega


/-- No later upgrade targets the prefix and no new child attaches to
a positive index in it. Column zero is allowed to acquire new children. -/
structure Boundary (N : Mat) (k : Nat) : Prop where
  pos : 0 < k
  size : k ≤ N.length
  prev : upg N (k-1) = none
  after : ∀ j c, k ≤ j → j < N.length → upg N j = some c → k ≤ c
  children : ∀ j i, k ≤ j → j < N.length → par N 0 j = some i → i = 0 ∨ k ≤ i

theorem boundary (ha : Atomic P) (hm : SInvX M) (hg : SInvX (graft P M)) (hne : M ≠ []) :
    Boundary (graft P M) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  have hi := List.length_pos_iff.mpr hne
  have he : col (graft P M) P.length = (1,0,0) := by
    change col _ (ix P 0) = _
    obtain ⟨h1,h2⟩ := (z0ok_of hm.r01 hm.r12) _ hi hm.e00
    rw [pcol hi,show col M 0 = (0,0,0) from Prod.ext hm.e00 (Prod.ext h1 h2)]; rfl
  refine ⟨hp,by rw [len]; omega,previous hp (e0_of_col he) (e2_of_col he),?_,?_⟩
  · intro j c hj hl hu
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hii : i < M.length := glength.mp hl
    change upg _ (ix P i) = _ at hu
    rw [upgrade hm hii] at hu
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact Nat.le_add_right _ _
  · intro j i hj hl h
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hi : c < M.length := glength.mp hl
    change par _ 0 (ix P c) = _ at h
    cases he : par M 0 c with
    | none =>
      rw [(root_par ha hm hg hi).mpr (col_zero_of_top (z0ok_of hm.r01 hm.r12) hm.e00 hi he)] at h
      exact .inl (Option.some.inj h).symm
    | some p =>
      rw [(par0 hi).mpr he] at h
      rw [← Option.some.inj h]
      exact .inr (Nat.le_add_right _ _)

namespace Boundary
variable {N : Mat} {k : Nat} (h : Boundary N k)
include h

theorem old_upg (hi : i < k) : upg (N.take k) i = upg N i := by
  rcases Nat.lt_or_ge (i+1) k with he|he
  · exact upg_take N he
  rw [show i = k-1 by omega,upg_take_last N h.size h.pos,h.prev]

theorem old_is (hi : i < k) : isUpg (N.take k) i = isUpg N i := by
  apply Bool.eq_iff_iff.mpr
  rw [isUpg_take N h.size i]
  unfold isUpg
  rw [List.any_eq_true]
  have := h.size
  constructor
  · rintro ⟨j,hj,hu⟩
    exact ⟨j,List.mem_range.mpr (by omega),by simp [hu]⟩
  · rintro ⟨j,hj,hu⟩
    have h' : upg N j = some i := by simpa using hu
    refine ⟨j,?_,h'⟩
    have hj' : j < k := by
      by_contra he
      exact hi.not_ge (h.after j i (by omega) (List.mem_range.mp hj) h')
    by_contra he
    rw [show j = k-1 by omega,h.prev] at h'
    contradiction

theorem old_child (hi : i < k) (hn : 0 < i) (hj : j ∈ Ytosk.children N i) : j < k := by
  by_contra he
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have := h.children _ _ (by omega : k ≤ j) hl hp
  omega

theorem old_kids (hi : i < k) (hn : 0 < i) :
    Ytosk.children (N.take k) i = Ytosk.children N i := by
  rw [children_take,List.filter_eq_self]
  exact fun _ hj => decide_eq_true (h.old_child hi hn hj)

theorem old_topped (hi : i < k) (hn : 0 < i) : topped (N.take k) i = topped N i := by
  unfold topped
  rw [h.old_kids hi hn]
  cases he : (Ytosk.children N i).getLast? with
  | none => rfl
  | some j =>
    simp only
    rw [col_take N (h.old_child hi hn (List.mem_of_getLast? he)),bump_take N hi]

theorem old_cnt {ρ : Valn} (hi : i < k) (hc : j ∈ Ytosk.children (N.take k) i) :
    cnt (N.take k) ρ i j = cnt N ρ i j := by
  obtain ⟨hj,hk⟩ := mem_children hc
  rw [List.length_take] at hk
  have hl : j < k := by omega
  unfold cnt
  rw [col_take N hl,bump_take N hi,h.old_is hl,h.old_topped hl (by omega)]

theorem same_o {ρ : Valn} (hi : i < k) (hn : 0 < i) :
    oRhs (N.take k) ρ i = oRhs N ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => h.old_cnt (ρ := ρ) hi hc),
    h.old_kids hi hn]

theorem same_v {ρ : Valn} (h10 : entry N 1 0 = 0) (hi : i < k) :
    vRhs (N.take k) ρ i = vRhs N ρ i := by
  rcases Nat.eq_zero_or_pos i with rfl|hn
  · unfold vRhs
    rw [entry_take N 1 hi, if_pos h10, if_pos h10]
  unfold vRhs
  rw [entry_take N 1 hi, entry_take N 2 hi, par_take N 1 i hi, h.old_upg hi]
  have he : ∀ j ∈ Ytosk.children (N.take k) i, bumpTerm (N.take k) ρ i j = bumpTerm N ρ i j := by
    intro j hj
    obtain ⟨hjl,hjx⟩ := mem_children hj
    rw [List.length_take] at hjx
    unfold bumpTerm
    rw [col_take N (by omega), bump_take N hi, h.old_kids (by omega : j < k) (by omega : 0 < j)]
  rw [List.map_congr_left he, h.old_kids hi hn]


theorem same (h10 : entry N 1 0 = 0) {ρ σ : Valn} {r : Bool → Nat → Nat}
    (hc : Cons N ρ) (hd : Cons (N.take k) σ) (hr : Rk (N.take k) r) (hi : i < k) (hn : 0 < i) :
    σ.o i = ρ.o i := by
  have := h.size
  have he : (N.take k).length = k := by rw [List.length_take]; omega
  have h := agree_off_at (fun b k => b = true ∧ k = 0) hc hd hr (by omega)
    (fun _ hj hn => h.same_o (by omega) (by simp at hn; omega))
    (fun _ hj _ => h.same_v h10 (by omega))
    (fun _ _ _ => ⟨by simp, fun _ hc _ => by have := (mem_children hc).1; simp; omega⟩)
    (fun _ _ _ _ => ⟨by simp,by simp,fun _ _ _ _ _ hk => by
      have := (mem_children hk).1; simp; omega⟩) i (by omega)
  exact h.1 (by simp; omega)

end Boundary

def terms (N : Mat) := (children N 0).map (cnt N (valuation N) 0)

theorem keep {N : Mat} {k : Nat} (h : Boundary N k)
    (h0 : entry N 1 0 = 0) (hs : Std N) (hn : N ≠ SRO)
    (hp : Std (N.take k)) (hp' : N.take k ≠ SRO) :
    (children (N.take k) 0).map (cnt N (valuation N) 0) = terms (N.take k) := by
  obtain ⟨r,hr⟩ := rk_std hp hp'
  apply List.map_congr_left
  intro j hj
  obtain ⟨hj',hjk⟩ := mem_children hj
  rw [List.length_take] at hjk
  rw [h.old_cnt h.pos hj]
  unfold cnt
  rw [h.same h0 (consistent hs hn) (consistent hp hp') hr (by omega) hj']

theorem prefix_terms {N : Mat} (h : Boundary N P.length) (ht : N.take P.length = P)
    (hs : Std N) (hn : N ≠ SRO) (hp : Std P) (hp' : P ≠ SRO) :
    (children P 0).map (cnt N (valuation N) 0) = terms P := by
  have hi := (sInvX_std' hs).resolve_left hn
  have he := keep h (hi.r01 _ hi.e00) hs hn (by rwa [ht]) (by rwa [ht])
  rwa [ht] at he

theorem root_kids (ha : Atomic P) (hm : SInvX M) (hg : SInvX (graft P M)) :
    children (graft P M) 0 = children P 0 ++ (roots M).map (ix P) := by
  have hp (j : Nat) (hj : j < P.length) : par (graft P M) 0 j = par P 0 j := by
    rw [← par_take _ _ _ hj,graft,List.take_left]
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_append]
    refine ⟨children_sorted _ _,List.Pairwise.map _ (fun _ _ h => ix_mono.mpr h) (roots_sorted _),?_⟩
    intro j hj i hi
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
    exact lt_of_lt_of_le (mem_children hj).2 (Nat.le_add_right _ _)
  intro j
  rw [mem_children_iff,len,List.mem_append,mem_children_iff,List.mem_map]
  constructor
  · rintro ⟨hl,hj⟩
    by_cases hn : j < P.length
    · exact .inl ⟨hn,(hp _ hn).symm.trans hj⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    exact .inr ⟨i,mem_roots.mpr ⟨by omega,(root_par ha hm hg (by omega)).mp hj⟩,rfl⟩
  · rintro (⟨hl,hj⟩|⟨i,hi,rfl⟩)
    · exact ⟨by omega,(hp _ hl).trans hj⟩
    obtain ⟨hl,hc⟩ := mem_roots.mp hi
    exact ⟨by unfold ix; omega,(root_par ha hm hg hl).mpr hc⟩

theorem terms_eq {t : T} (ha : Atomic P) (hp : Std P) (hp' : P ≠ SRO)
    (ht : Tree M t) (hs : Std (graft P M)) (hn : graft P M ≠ SRO) :
    terms (graft P M) = terms P ++ summands t := by
  by_cases he : M = []
  · subst M; rw [← ht.eval]
    change terms (graft P []) = terms P ++ []
    simp [graft]
  have hm := Tower.inv ht
  have hg := (sInvX_std' hs).resolve_left hn
  have hk := boundary ha hm hg he
  have he' := prefix_terms hk (by rw [graft,List.take_left]) hs hn hp hp'
  unfold terms at he' ⊢
  rw [root_kids ha hm hg,List.map_append,he',List.map_map]
  congr 1
  obtain ⟨r,hr⟩ := rk_std ht.data.1 ht.data.2.1
  rw [← ht.data.2.2.eq [] _ r (inner hm (consistent hs hn)) hr]
  apply List.map_congr_left
  intro i hi
  obtain ⟨hl,hz⟩ := mem_roots.mp hi
  rw [Function.comp_apply,Lift.clean (by rw [p2 hl,e2_of_col hz])]
  simp [inside]

theorem take (P M : Mat) (r : Nat) : (graft P M).take (P.length+r) = graft P (M.take r) := by
  unfold graft
  rw [List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.map_take]

theorem par2 (hi : i < M.length) :
    par (graft P M) 2 (P.length+i) = some (P.length+j) ↔ par M 2 i = some j := by
  rw [par2_iff _ (by rw [len]; omega), par2_iff _ hi]
  exact (TRIO.nextrel2_append_right P (M.map up) j i).trans (by rw [Tower.next2])

theorem ip (P : Mat) (i : Nat) : P.length + i = ix P i := rfl

theorem gexp {r l : Nat} (h : r+l ≤ M.length) (d e n : Nat) :
    TRIO.gexp (graft P M) (P.length+r) l d e n = graft P (TRIO.gexp M r l d e n) := by
  have he (k : Nat) : TRIO.gcopy (graft P M) (P.length+r) l d e k =
      (TRIO.gcopy M r l d e k).map up := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hl : j < l := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul,
      ← entry_eq, Nat.add_assoc]
    have h' : r+j < M.length := by omega
    have hg : TRIO.le1 (graft P M) (P.length+r) (P.length+(r+j)) ↔ TRIO.le1 M r (r+j) := by
      rw [graft, TRIO.le1_append_right, Tower.le1]
    simp only [ip P, p0 h', p1 h', p2 h']
    simp only [ix]
    unfold up
    split_ifs <;> simp only [List.getElem_range', Nat.one_mul, Nat.add_assoc, hg] at * <;>
      first | contradiction | (simp; omega)
  rw [TRIO.gexp, take, TRIO.gexp]
  simp only [TRIO.gcopies, he]
  simp only [graft, List.map_append, List.map_flatMap, List.append_assoc]

theorem expansion_data (ha : Atomic P) (hI : SInvX M) (hne : M ≠ []) (hcol : col M (lastIdx M) ≠ (0,0,0)) :
    ∃ r d e, r < lastIdx M ∧ (∀ n, expand M n = TRIO.gexp M r (lastIdx M-r) d e n) ∧
      ∀ n, expand (graft P M) n = graft P (expand M n) := by
  unfold lastIdx at *

  have hplen := List.length_pos_iff.mpr ha.1
  have hpos := List.length_pos_iff.mpr hne
  have hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := by
    rintro ⟨e0, e1, e2⟩
    apply hcol
    exact Prod.ext e0 (Prod.ext e1 e2)
  have hx0 : 0 < entry M 0 (M.length - 1) := by
    rcases Nat.eq_zero_or_pos (entry M 0 (M.length - 1)) with he | he
    · obtain ⟨e1, e2⟩ := (z0ok_of hI.r01 hI.r12) (M.length - 1) (by omega) he
      exact (hz ⟨he, e1, e2⟩).elim
    · exact he
  have hM : 2 ≤ M.length := by
    by_contra he
    rw [show M.length - 1 = 0 by omega, hI.e00] at hx0; omega
  have hi : M.length-1 < M.length := by omega
  have hl : (graft P M).length-1 = P.length+(M.length-1) := by rw [len]; omega
  have ht' : TRIO.srow (graft P M) ((graft P M).length-1) = TRIO.srow M (M.length-1) := by
    unfold TRIO.srow
    simp only [hl, ip P, ← entry_eq, p1 hi, p2 hi]; rfl
  obtain ⟨r,hr⟩ := parLast_of hI.e00 hI.r01 hI.r12 hcol
  have hp : par (graft P M) (TRIO.srow (graft P M) ((graft P M).length-1)) ((graft P M).length-1) =
      some (P.length+r) := by
    rw [ht',hl]
    unfold TRIO.srow at hr ⊢
    split at hr
    · rename_i hb; rw [if_pos hb]; exact (par2 hi).mpr hr
    · rename_i hb; rw [if_neg hb]
      split at hr
      · rename_i ha; rw [if_pos ha]; exact (par1 hi).mpr hr
      · rename_i ha; rw [if_neg ha]; exact (par0 hi).mpr hr
  have hrl := par_lt _ _ _ _ hr
  have hr' : r < M.length := by omega
  let d := if 0 < TRIO.srow M (M.length-1) then
    TRIO.entry M 0 (M.length-1) - TRIO.entry M 0 r else 0
  let e := if 1 < TRIO.srow M (M.length-1) then
    TRIO.entry M 1 (M.length-1) - TRIO.entry M 1 r else 0
  have he (n : Nat) : expand M n = TRIO.gexp M r (M.length-1-r) d e n :=
    expand_eq_gexp _ n hM hz hr
  refine ⟨r,d,e,hrl,he,?_⟩
  intro n
  rw [expand_eq_gexp _ n (by rw [len]; omega) (fun hh => by
    have := hh.1; rw [hl, ip P, ← entry_eq, p0 hi] at this; omega) hp, ht', hl,
    Nat.add_sub_add_left, he]
  simp only [ip P, ← entry_eq, p0 hi,p0 hr',p1 hi,p1 hr',Nat.add_sub_add_right]
  exact gexp (by omega) d e n


theorem zero_step (ha : Atomic P) (hg : SInvX (graft P M))
    (hne : M ≠ []) (hz : col M (lastIdx M) = (0,0,0)) :
    Copies (graft P M) (graft P (expand M 0)) := by
  have hp := List.length_pos_iff.mpr ha.1
  have hl := List.length_pos_iff.mpr hne
  have hc : col (graft P M) (P.length+lastIdx M) = (1,0,0) := by
    rw [ip,pcol (by unfold lastIdx; omega),hz]; rfl
  have hh := Snoc.copies (x := P.length+lastIdx M) (M := graft P M)
    (by rw [len,lastIdx]; omega) (by omega) hc (atomic ha) hg.e00
  rw [take] at hh
  rw [expand_zero_last hne hz]
  exact hh

theorem fold {l : List T} {t : T} (h : isOT (app (sumN l) t) = true) :
    sumN (l ++ summands t) = app (sumN l) t := by
  induction t generalizing l with
  | z => simp [summands]
  | psi a b c _ _ ih =>
    have he : app (sumN l) (psi a b c) = app (app (sumN l) (psi a b z)) c :=
      (app_assoc (sumN l) (psi a b z) c).symm
    rw [he] at h ⊢
    have ho := isOT_app_left h
    have hs : sumN (l ++ [psi a b z]) = app (sumN l) (psi a b z) := by
      simp only [sumN,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact (congrArg sf (add_eq_app ho)).trans (sf_ot ho)
    rw [← hs] at h ⊢
    rw [← ih h,List.append_assoc]; rfl

def wrap (b x : T) := psi z (app b x) z

structure Seed (P : Mat) (b : T) : Prop where
  atomic : Atomic P
  tree : Tree P (psi z b z)
  argOT : isOT (Snoc.arg P) = true
  rawLarge : ∀ q ∈ summands (Snoc.arg P), Om one ≤ q

variable {b x y : T}

theorem Seed.normal (s : Seed P b) : spArg z z (Snoc.arg P) = b := by
  have ht := Snoc.raw_root s.atomic s.tree
  rw [Snoc.root_formula s.atomic s.tree.data.1 s.tree.data.2.1 s.argOT] at ht
  exact (T.psi.inj ht).2.1

theorem Seed.large (s : Seed P b) : ∀ q ∈ summands b, Om one ≤ q := by
  rw [← s.normal]
  exact spArg_summands_ge ⟨one,z,rfl⟩ _ _ s.argOT s.rawLarge (by simp [summands])

theorem Seed.attach (s : Seed P b) (hx : isOT x = true) (hl : head x ≤ Om one) :
    isOT (app (Snoc.arg P) x) = true :=
  isOT_app_of s.argOT hx (fun q hq => hl.trans (s.rawLarge q hq))

theorem wrap_lt (b : T) (h : x < y) : wrap b x < wrap b y :=
  psi_lt_psi.mpr (.inr (.inl ⟨rfl,(app_lt_app_left_iff _).mpr h⟩))

theorem wrap_le (b : T) (h : x ≤ y) : wrap b x ≤ wrap b y :=
  h.elim (fun e => (wrap_lt b e).le) (fun e => le_of_eq (congrArg (wrap b) e))

def tower (b : T) : Nat → T
  | 0 => z
  | n+1 => wrap b (tower b n)

theorem growth (n : Nat) (hx : x ≤ tower b n) : x < wrap b x := by
  induction n generalizing x with
  | zero => rw [show x = z from le_antisymm hx (z_le x)]; exact z_lt_psi _ _ _
  | succ n ih =>
    rcases le_or_gt x (tower b n) with h|h
    · exact ih h
    · exact lt_of_le_of_lt hx (wrap_lt b h)

theorem wrap_ot (s : Seed P b) (hot : isOT x = true) (hg : x < wrap b x) :
    isOT (wrap b x) = true := by
  have hb := s.tree.data.2.2.ot
  have ha : isOT (app b x) = true := by
    apply isOT_app_of (isOT_arg hb) hot
    intro q hq
    exact le_trans (head_le_of_lt hg) (le_trans (by
      change psi z _ z ≤ psi one z z
      exact (psi_lt_psi.mpr (.inl (z_lt_psi _ _ _))).le) (s.large q hq))
  refine isOT_psi_iff.mpr ⟨rfl, ha, rfl, z_le _, ?_⟩
  intro g hg'
  rw [comps_app] at hg'
  rcases List.mem_append.mp hg' with h | h
  · exact lt_of_lt_of_le (comps_lt hb g h) (le_app_self _ _)
  cases x with
  | z => simp [comps] at h
  | psi a d c =>
    have hh := lt_of_le_of_lt (head_le_self _) hg
    change psi a d z < psi z (app b _) z at hh
    rcases psi_lt_psi.mp hh with h1 | ⟨rfl,h1⟩ | ⟨_,_,h1⟩
    · exact (not_lt_z _ h1).elim
    · exact lt_of_le_of_lt (comps_tail_le hot (le_refl (psi z d z)) g h) h1
    · exact (not_lt_z _ h1).elim

theorem Seed.extend (s : Seed P b) (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO)
    (he : Snoc.arg M = app (Snoc.arg P) x) (hl : head x ≤ Om one)
    (ho : isOT (psi z (app b x) z) = true) : Roots M (psi z (app b x) z) := by
  have ht : isOT (Snoc.arg M) = true := by
    rw [he]; exact s.attach (isOT_app_right (isOT_arg ho)) hl
  have hv := Snoc.root_formula ha hs hn ht
  rw [he,spArg_app,s.normal,← sp_eq_spArg,sp_fold x b ho] at hv
  rw [← hv]
  exact Forest.atom (consistent hs hn) ha hs hn (by rw [hv]; exact ho)

theorem graft_roots (s : Seed P b) (ht : Tree M x) (hg : x < wrap b x)
    (hs : Std (graft P M)) (hn : graft P M ≠ SRO) : Roots (graft P M) (wrap b x) := by
  have ho := wrap_ot s ht.data.2.2.ot hg
  have hl : head x ≤ Om one := (head_le_self _).trans (val_lt_Om1 (Tower.val ht)).le
  apply s.extend (atomic s.atomic) hs hn _ hl ho
  change sumN (terms _) = _
  rw [terms_eq s.atomic s.tree.data.1 s.tree.data.2.1 ht hs hn]
  exact fold (s.attach ht.data.2.2.ot hl)


theorem wrapped_cof {x y : T} (hx : isOT x = true) (hn : x ≠ z) (hc : cof x = .omega)
    (hw : isOT (wrap b x) = true) (hy : isOT y = true) (hl : y < wrap b x) :
    ∃ t, isOT t = true ∧ t < x ∧ y ≤ wrap b t := by
  have hs : isSucc (app b x) = false := by
    rw [isSucc_app _ hn]
    exact Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [hc] at this; contradiction)
  have ha : app b x ≠ z := fun h => hn (app_eq_z h).2
  have ho : cof (wrap b x) = .omega := by
    rw [wrap, cof, if_neg ha, if_neg (by rw [hs]; simp), cof_app _ hn, hc]
  obtain ⟨k,hk⟩ := fs_cof_omega _ hw ho y hy hl
  have ht := fs_ot_lt hx ⟨isOT_natT k, by rw [hc]; exact ⟨k,rfl⟩⟩
  refine ⟨_,ht.1,ht.2,?_⟩
  rw [wrap, fs, if_neg ha, if_neg (by rw [hs]; simp), cof_app _ hn, hc] at hk
  simp only [fs_app _ hn] at hk
  exact hk.le

theorem graft_tree (s : Seed P b) (h : Tree M x) {k : Nat} (hk : x ≤ tower b k)
    (hp : Std (graft P M)) (hs : graft P M ≠ SRO) : Tree (graft P M) (wrap b x) := by
  induction h with
  | @node M x f std ne roots kids lt cof ih =>
    have ht : Tree M x := .node f std ne roots kids lt cof
    have hr := graft_roots s ht (growth k hk) hp hs
    by_cases hn : M = []
    · subst M
      rw [← ht.eval]
      change Tree (graft P []) (wrap b z)
      simpa [graft,wrap] using s.tree
    have recstep (n : Nat) := ih n hn (le_trans (lt n hn).le hk)
    by_cases hz : col M (lastIdx M) = (0,0,0)
    · have he := zero_step s.atomic ((sInvX_std' hp).resolve_left hs) hn hz
      have he1 : expand (graft P M) 1 = graft P (expand M 0) := by rw [he]; simp
      have h1 := Std.exp 1 hp
      have h2 := expand_ne_SRO hp 1
      rw [he1] at h1 h2
      have ht' := recstep 0 h1 h2
      have hx : Single (wrap b (f 0)) := ⟨ht'.data.2.2.ot, _, _, rfl⟩
      have es : x = app (f 0) one := by
        have hc := Tower.val (kids 0 hn)
        rw [expand_zero_last hn hz] at hc
        exact val_zero_last hn hz (Tower.val ht) hc (kids 0 hn).data.2.2.ot
      have hc : Ytosk.cof (wrap b x) = .omega := by
        rw [es, wrap, ← app_assoc, cof_succ_arg]
      have hf (n : Nat) : fs (wrap b x) (natT n) = mulT (wrap b (f 0)) n := by
        rw [es, wrap, ← app_assoc, fs_succ_arg]; rfl
      refine .node _ hp hs hr (fun n _ => Lift.copies_tree ht' hx hp he n) ?_ ?_
      · intro n _
        rw [← hf]
        exact (fs_ot_lt hr.ot ⟨isOT_natT n, by rw [hc]; exact ⟨_,rfl⟩⟩).2
      · intro y hy hl
        obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot hc y hy hl
        rw [hf] at hj
        exact ⟨j,hj.le⟩
    · obtain ⟨_,_,_,_,_,he⟩ := expansion_data s.atomic (Tower.inv ht) hn hz
      refine .node (fun n => wrap b (f n)) hp hs hr ?_ (fun n _ => wrap_lt b (lt n hn)) ?_
      · intro n _
        have h1 := Std.exp n hp
        have h2 := expand_ne_SRO hp n
        rw [he] at h1 h2 ⊢
        exact recstep n h1 h2
      · intro y hy hl
        obtain ⟨hne,ho⟩ := Tower.limit_cof ht hn hz
        obtain ⟨t,hot,hlt,hle⟩ := wrapped_cof roots.ot hne ho hr.ot hy hl
        obtain ⟨n,hv⟩ := cof t hot hlt
        exact ⟨n, le_trans hle (wrap_le b hv)⟩


def diag (P : Mat) := P ++ [(1,1,0)]
def endArg (b : T) := app b (Om one)

theorem end_ot (s : Seed P b) : isOT (psi z (endArg b) z) = true := by
  have ho := s.tree.data.2.2.ot
  have h1 : isOT (endArg b) = true :=
    isOT_app_of (isOT_arg ho) (by decide : isOT (Om one) = true) s.large
  refine isOT_psi_iff.mpr ⟨rfl,h1,rfl,z_le _,?_⟩
  intro g hg
  rw [endArg,comps_app] at hg
  rcases List.mem_append.mp hg with h|h
  · exact lt_of_lt_of_le (comps_lt ho g h) (le_app_self _ _)
  · have he : g = z := by
      change g ∈ [z,z] at h
      simpa using h
    rw [he,endArg]
    exact lt_of_le_of_lt (z_le b) ((app_lt_app_left_iff b).mpr (z_lt_psi _ _ _) |>
      (fun hh => by rwa [app_z_right] at hh))

theorem lastcol (P : Mat) : col (diag P) P.length = (1,1,0) := Blocks.col_right P [(1,1,0)] 0

theorem diag_len (P : Mat) : (diag P).length = P.length+1 := by simp [diag]

theorem diag_atomic (ha : Atomic P) : Atomic (diag P) := by
  refine ⟨by simp [diag],?_⟩
  intro i hi hh
  by_cases hl : i < P.length
  · simpa [diag,entry,List.getD_eq_getElem?_getD,List.getElem?_append_left hl] using ha.2 i hi hl
  rw [diag_len] at hh
  rw [show i = P.length by omega,e0_of_col (lastcol P)]
  decide

theorem diag_par (ha : Atomic P) (h : SInvX (diag P)) :
    par (diag P) 0 P.length = some 0 ∧ par (diag P) 1 P.length = some 0 := by
  have h0 := h.e00
  have h1 := h.r01 _ h0
  have hp : par (diag P) 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col (lastcol P),h0]
    exact ⟨List.length_pos_iff.mpr ha.1,by decide,fun j hj h' =>
      (diag_atomic ha).2 _ hj (by rw [diag_len]; omega)⟩
  exact ⟨hp,by rw [par,hp,climb,if_pos (by rw [h1,e1_of_col (lastcol P)]; decide)]⟩

theorem diag_boundary (ha : Atomic P) (h : SInvX (diag P)) : Boundary (diag P) P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  have hl := diag_len P
  refine ⟨hp,by omega,previous hp (e0_of_col (lastcol P)) (e2_of_col (lastcol P)),?_,?_⟩
  · intro j c hj _ hu
    have := upg_succ_lt hu; omega
  · intro j i hj hh he
    rw [show j = P.length by omega,(diag_par ha h).1] at he
    exact .inl (Option.some.inj he).symm

theorem diag_arg (s : Seed P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) :
    Snoc.arg (diag P) = endArg (Snoc.arg P) := by
  have hi := (sInvX_std' hs).resolve_left hn
  have hp := diag_par s.atomic hi
  have ht : (diag P).take P.length = P := List.take_left
  have he := prefix_terms (diag_boundary s.atomic hi) ht hs hn s.tree.data.1 s.tree.data.2.1
  have hc := consistent hs hn
  have hx := (diag_len P).symm
  have hl : P.length < (diag P).length := by omega
  have hk : children (diag P) 0 = children P 0 ++ [P.length] := by
    have hh := children_split_x hx (mem_children_iff.mpr ⟨hl,hp.1⟩)
    rwa [← children_take,ht] at hh
  have hroot : (valuation (diag P)).v 0 = z := by
    rw [(hc _ (by omega : 0 < (diag P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  have hlast : cnt (diag P) (valuation (diag P)) 0 P.length = Om one := by
    obtain ⟨ho,hv⟩ := hc _ hl
    rw [vRhs,e1_of_col (lastcol P),e2_of_col (lastcol P),if_neg (by decide),if_pos rfl,hp.2,
      vOpt,hroot,upg,if_pos (by omega)] at hv
    rw [Lift.clean (e2_of_col (lastcol P)),ho,oRhs,hv,children_last_nil hx]
    rfl
  unfold Snoc.arg
  rw [hk,List.map_append,he,List.map_singleton,hlast]
  exact fold (s.attach (x := Om one) (by decide) le_rfl)

theorem diag_expand (ha : Atomic P) (hi : SInvX (diag P)) (n : Nat) :
    expand (diag P) n = (List.range n).flatMap (fun k =>
      P.map (fun c => (c.1+k,c.2))) := by
  have hlen := diag_len P
  have hp := List.length_pos_iff.mpr ha.1
  have hr := (diag_par ha hi).2
  have he : (diag P).length - 1 = P.length := by omega
  have ht : TRIO.srow (diag P) ((diag P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col (lastcol P),e1_of_col (lastcol P)]
    rfl
  have hx : par (diag P) (TRIO.srow (diag P) ((diag P).length - 1)) ((diag P).length - 1) =
      some 0 := by rwa [ht,he]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col (lastcol P)] at this; contradiction) hx, ht,he]
  have hc (k : Nat) : TRIO.gcopy (diag P) 0 P.length 1 0 k =
      P.map (fun c => (c.1+k,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < P.length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (diag P) j = P[j] := by
      rw [← col_take _ hl,diag,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col (lastcol P),TRIO.gexp,TRIO.gcopies,hc]

theorem diag_step (ha : Atomic P) (hi : SInvX (diag P)) (n : Nat) :
    expand (diag P) (n+1) = graft P (expand (diag P) n) := by
  rw [diag_expand ha hi,diag_expand ha hi, Nat.add_comm n 1, List.range_add,
    List.flatMap_append,List.flatMap_map,graft,List.map_flatMap]
  simp [up,Function.comp_def,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem end_ne (b : T) : endArg b ≠ z := fun h => (show Om one ≠ z by decide) (app_eq_z h).2
theorem end_cof (b : T) : cof (endArg b) = .big z := by
  rw [endArg,cof_app _ (by decide : Om one ≠ z)]; rfl

theorem diag_cof (b : T) : cof (psi z (endArg b) z) = .omega := by
  have he : isSucc (endArg b) = false := by
    rw [endArg,isSucc_app _ (by decide : Om one ≠ z)]; rfl
  rw [cof, if_neg (end_ne b),if_neg (by rw [he]; decide),end_cof]
  rfl

theorem diag_fs (b : T) (n : Nat) : fs (psi z (endArg b) z) (natT n) = tower b (n+1) := by
  have he (x : T) : fs (endArg b) x = app b x := by
    rw [endArg,fs_app _ (by decide : Om one ≠ z)]; rfl
  have hg : gam z (endArg b) n = tower b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih]; rfl
  rw [fs_psi_diag (end_ne b) (end_cof b) (by decide),hg,he]
  rfl

theorem diag_kids (s : Seed P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) (n : Nat) :
    Tree (expand (diag P) n) (tower b n) := by
  have hi := (sInvX_std' hs).resolve_left hn
  induction n with
  | zero =>
    rw [diag_expand s.atomic hi]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have h1 := Std.exp (n+1) hs
    have h2 := expand_ne_SRO hs (n+1)
    rw [diag_step s.atomic hi] at h1 h2 ⊢
    exact graft_tree s ih (k := n) le_rfl h1 h2

theorem advance (s : Seed P b) (hs : Std (diag P)) (hn : diag P ≠ SRO) :
    Seed (diag P) (endArg b) := by
  have ht := diag_arg s hs hn
  have hot := end_ot s
  have ha := diag_atomic s.atomic
  refine ⟨ha,?_,by rw [ht]; exact s.attach (x := Om one) (by decide) le_rfl,?_⟩
  · refine .node (tower b) hs hn (s.extend (x := Om one) ha hs hn ht le_rfl hot)
      (fun n _ => diag_kids s hs hn n) ?_ ?_
    · intro n _
      cases n with
      | zero => exact z_lt_psi _ _ _
      | succ n =>
        rw [← diag_fs]
        exact (fs_ot_lt hot ⟨isOT_natT n,by rw [diag_cof]; exact ⟨n,rfl⟩⟩).2
    · intro y hy hl
      obtain ⟨n,h⟩ := fs_cof_omega _ hot (diag_cof b) _ hy hl
      rw [diag_fs] at h
      exact ⟨_,h.le⟩
  · intro q hq
    rw [ht,endArg,summands_app] at hq
    rcases List.mem_append.mp hq with h|h
    · exact s.rawLarge q h
    · rw [List.mem_singleton.mp h]; exact le_rfl


end Ytosk.Inverse.Graft

#print axioms Ytosk.Inverse.Graft.inner
#print axioms Ytosk.Inverse.Graft.terms_eq
#print axioms Ytosk.Inverse.Graft.graft_tree
#print axioms Ytosk.Inverse.Graft.diag_expand
#print axioms Ytosk.Inverse.Graft.diag_arg
#print axioms Ytosk.Inverse.Graft.diag_fs
#print axioms Ytosk.Inverse.Graft.advance
