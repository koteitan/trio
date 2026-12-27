import Inverse.Tower

/-! # Splitting a standard three-row matrix at its roots

An initial block with just one root controls all matrices obtained by
copying it and subsequently expanding its final copy.
-/
namespace Ytosk.Inverse.Forest
open T Relation Witness
open Stack (Roots Tree)
open Lift (lastIdx)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

variable {P M : Mat} {i j : Nat}

/-- The first row is positive after column zero. -/
def Atomic (M : Mat) := M ≠ [] ∧ ∀ i, 0 < i → i < M.length → 0 < entry M 0 i

theorem Atomic.roots_eq (ha : Atomic M) (hs : Std M) : roots M = [0] := by
  have he := TRIO.stps_head ((std_stts hs).resolve_left ha.1)
  have hz : col M 0 = (0,0,0) := by cases M <;> exact he
  apply eq_of_sorted_mem _ _ (roots_sorted _) (by simp)
  intro i
  rw [mem_roots, List.mem_singleton]
  constructor
  · rintro ⟨hi,hc⟩
    by_contra hn
    exact (ha.2 i (by omega) hi).ne' (e0_of_col hc)
  · rintro rfl; exact ⟨List.length_pos_iff.mpr ha.1,hz⟩

theorem Atomic.single {x : T} (ha : Atomic M) (ht : Tree M x) : Single x := by
  obtain ⟨ρ,r,hc,hr,_⟩ := Tower.val ht
  have he := ht.data.2.2.eq [] ρ r hc hr
  simp only [ha.roots_eq ht.data.1, List.map_singleton, List.length_nil, Nat.zero_add] at he
  have hx : Single (ρ.o 0) := ht.data.2.2.single _ (by rw [← he]; simp)
  have h : ρ.o 0 = x := eq_of_summands (by
    rw [← he]; obtain ⟨_,_,_,e⟩ := hx; rw [e]; rfl)
  exact h ▸ hx

theorem base (n : Nat) : Atomic (expand SRO n) := by
  refine ⟨List.length_pos_iff.mp (by rw [expand_SRO_length]; omega), ?_⟩
  rw [expand_SRO_eq]
  exact fun _ h hi => Mlen_e0_pos (by simpa [Mlen] using hi) h

theorem positive {r L d e n : Nat} (h : Atomic M) (hl : r + L + 1 = M.length)
    (hp : r ≠ 0 ∨ d ≠ 0) (hi : 0 < i) (hb : i < (TRIO.gexp M r L d e n).length) :
    0 < entry (TRIO.gexp M r L d e n) 0 i := by
  rw [TRIO.gexp_length hl] at hb
  by_cases hn : i < r
  · rw [entry0_gexp_low hl hn]
    exact h.2 _ hi (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  have hu : u < n * L := by omega
  have hL : 0 < L := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hu; omega)
  have hk : u / L < n := (Nat.div_lt_iff_lt_mul hL).mpr hu
  have hq := Nat.mod_lt u hL
  have he : u = u / L * L + u % L := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [he, entry0_gexp_mir hl hk hq]
  by_cases hx : 0 < r + u % L
  · have := h.2 _ hx (by omega); omega
  have h1 : 0 < u / L := by
    by_contra h0
    have : u / L = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, zero_mul] at he
    omega
  exact Nat.add_pos_right _ (Nat.mul_pos h1 (by omega))

def Certified (M : Mat) := Tree M (evaluate M)

/-- A nonempty forest is controlled by its first block. -/
def Family (M : Mat) := M = [] ∨ ∃ A B : trio.State, Atomic A.1 ∧
    M = A.1 ++ B.1 ∧ (Certified A.1 → Certified M)

theorem atomic_family (h : Atomic M) (hs : Std M) (hn : M ≠ SRO) : Family M :=
  .inr ⟨⟨M,hs,hn⟩,⟨[],Interval.standard (Interval.high_step 0)⟩,h,
    (List.append_nil _).symm,id⟩

def Copies (M P : Mat) :=
  ∀ n, expand M n = (List.range n).flatMap (fun _ => P)

theorem copies_family (h : Copies M P) (hp : Atomic P) (hs : Std M) (n : Nat) :
    Family (expand M n) := by
  cases n with
  | zero => left; rw [h]; rfl
  | succ n =>
    have e1 : expand M 1 = P := by rw [h]; simp
    have h1 := Std.exp 1 hs
    have h2 := expand_ne_SRO hs 1
    rw [e1] at h1 h2
    refine .inr ⟨⟨P,h1,h2⟩,⟨expand M n,.exp _ hs,expand_ne_SRO hs _⟩,hp,?_,?_⟩
    · change expand M (n+1) = P ++ expand M n
      rw [h, h, Nat.add_comm n 1, List.range_add, List.flatMap_append, List.flatMap_map]
      simp
    · intro ht
      have ht' := Lift.copies_tree ht (hp.single ht) hs h (n+1)
      unfold Certified
      rw [ht'.eval]; exact ht'

theorem copy_eq (h : 2 ≤ M.length)
    (hz : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
      TRIO.entry M 2 (M.length-1) = 0))
    (hr : par M (TRIO.srow M (M.length-1)) (M.length-1) = some 0)
    (ht : TRIO.srow M (M.length-1) = 0) : Copies M (M.take (M.length-1)) := by
  intro n
  rw [expand_eq_gexp_t0 _ n h hz hr ht]
  have he (k : Nat) : TRIO.gcopy M 0 (M.length-1-0) 0 0 k = M.take (M.length-1) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hk : j < M.length := by simp at hj'; omega
    unfold TRIO.gcopy
    simp only [List.getElem_take, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
      Nat.mul_zero, ite_self, Nat.add_zero, ← entry_eq, ← col_eq_entries]
    simp [col, List.getD_eq_getElem?_getD, hk]
  simp only [TRIO.gexp, TRIO.gcopies, List.take_zero, List.nil_append, he]

theorem Atomic.take (ha : Atomic M) (hl : 2 ≤ M.length) : Atomic (M.take (M.length-1)) := by
  refine ⟨List.length_pos_iff.mp (by simp; omega), ?_⟩
  intro i hi h
  rw [List.length_take] at h
  have he : i < M.length := by omega
  unfold entry
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), List.getElem_take]
  simpa [entry, List.getD_eq_getElem?_getD, he] using ha.2 i hi he

theorem atomic_step (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) (n : Nat) :
    Family (expand M n) := by
  by_cases he : expand M n = []
  · exact .inl he
  have hi := (sInvX_std' hs).resolve_left hn
  have hl : 2 ≤ M.length := by
    by_contra hh
    have := List.length_pos_iff.mpr ha.1
    have hc : col M (M.length-1) = (0,0,0) := by
      have hm := mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs]; simp)
      rw [show M.length-1 = 0 by omega]; exact hm.2
    apply he; rw [expand_zero_last ha.1 hc, show M.length-1 = 0 by omega, List.take_zero]
  have hx := ha.2 (M.length-1) (by omega) (by omega)
  have hz : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
      TRIO.entry M 2 (M.length-1) = 0) := by rw [← entry_eq]; omega
  obtain ⟨r,hr⟩ := parLast_of hi.e00 hi.r01 hi.r12
    (show col M (M.length-1) ≠ (0,0,0) from fun e => hx.ne' (e0_of_col e))
  have hrl := par_lt _ _ _ _ hr
  by_cases hb : r = 0 ∧ TRIO.srow M (M.length-1) = 0
  · obtain ⟨rfl,ht⟩ := hb
    exact copies_family (copy_eq hl hz hr ht) (ha.take hl) hs n
  refine atomic_family ⟨he,?_⟩ (.exp n hs) (expand_ne_SRO hs n)
  rw [expand_eq_gexp _ n hl hz hr]
  intro i h1 h2
  refine positive ha (by omega) ?_ h1 h2
  by_cases h : r = 0
  · subst r; right
    rw [if_pos (show 0 < TRIO.srow M (M.length-1) by omega), ← entry_eq, ← entry_eq, hi.e00]
    omega
  exact .inl h

theorem family (hs : Std M) (hn : M ≠ SRO) : Family M := by
  induction hs with
  | sro => contradiction
  | @exp M n hs ih =>
    by_cases he : M = SRO
    · subst M; exact atomic_family (base n) (.exp _ .sro) hn
    rcases ih he with rfl | ⟨A,B,ha,rfl,h⟩
    · exact .inl rfl
    by_cases hb : B.1 = []
    · rw [hb,List.append_nil]; exact atomic_step ha A.2.1 A.2.2 n
    refine .inr ⟨A,trio.step B n,ha,Blocks.step_append A.1 B hb n,?_⟩
    exact fun ht => ((h ht).child (by simp [hb]) n).1

/-! ## The evaluator is independent of the prefix before a root. -/

def ix (P : Mat) (i : Nat) := P.length + i

theorem ex0 (_hi : i < M.length) : entry (P ++ M) 0 (ix P i) = entry M 0 i := by
  rw [ix, Blocks.ent_right]
theorem ex1 (_hi : i < M.length) : entry (P ++ M) 1 (ix P i) = entry M 1 i := by
  rw [ix, Blocks.ent_right]
theorem ex2 (_hi : i < M.length) : entry (P ++ M) 2 (ix P i) = entry M 2 i := by
  rw [ix, Blocks.ent_right]
theorem cx (_hi : i < M.length) : col (P ++ M) (ix P i) = col M i := by
  rw [ix, Blocks.col_right]

theorem ix_lt : ix P i < (P ++ M).length ↔ i < M.length := by
  simp [ix]
theorem ix_inj : Function.Injective (ix P) := fun _ _ h => by unfold ix at h; omega
theorem ix_mono : ix P i < ix P j ↔ i < j := by simp [ix]
theorem ix_succ (P : Mat) (i : Nat) : ix P (i+1) = ix P i + 1 := rfl

theorem par1 (hi : i < M.length) :
    par (P ++ M) 1 (ix P i) = some (ix P j) ↔ par M 1 i = some j := by
  rw [par1_iff _ (ix_lt.mpr hi)]
  unfold ix
  rw [TRIO.nextrel1_append_right, ← par1_iff _ hi]

theorem par0 (hi : i < M.length) :
    par (P ++ M) 0 (ix P i) = some (ix P j) ↔ par M 0 i = some j := by
  rw [par0_iff _ (ix_lt.mpr hi)]
  unfold ix
  rw [TRIO.nextrel0_append_right, ← par0_iff _ hi]

theorem path (hi : i < M.length) :
    ReflTransGen (StepRel (par (P ++ M) 0)) (ix P j) (ix P i) ↔
    ReflTransGen (StepRel (par M 0)) j i := by
  have he : TRIO.le0 (P ++ M) (ix P j) (ix P i) ↔ TRIO.le0 M j i := by
    rw [ix, ix, TRIO.le0_append_right]
  constructor
  · intro h
    have hle := stepRel_rtg_le _ (par_lt _ _) h
    apply (rtg_step0_iff M hi).mpr
    exact (he.mp ⟨by have := (ix_lt (P := P)).mpr hi; omega,
      ix_lt.mpr hi, (rtg_step0_iff _ (ix_lt.mpr hi)).mp h⟩).2.2
  · intro h
    have hle := stepRel_rtg_le _ (par_lt _ _) h
    apply (rtg_step0_iff _ (ix_lt.mpr hi)).mpr
    exact (he.mpr ⟨by omega,hi,(rtg_step0_iff _ hi).mp h⟩).2.2

theorem climb_iff {f g : Nat → Bool} {a b : Nat}
    (hfg : ∀ q, q < M.length → f (ix P q) = g q)
    (hi : i < M.length) (hj : j < M.length) (ha : ix P i < a) (hb : i < b) :
    climb (par (P ++ M) 0) f a (some (ix P i)) = some (ix P j) ↔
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
    upg (P ++ M) (ix P i) = some (ix P j) ↔ upg M i = some j := by
  by_cases hs : i+1 < M.length
  · by_cases he : entry M 1 i = 0 ∨ entry M 2 i = 1
    · simp only [upg, ex1 hi, ex2 hi]
      rcases he with e | e <;> simp [e]
    have hi1 : entry M 1 i ≠ 0 := fun e => he (.inl e)
    obtain ⟨m,hm⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero hi1)
    have hl := par_lt _ _ _ _ hm
    have hm' : m < M.length := by omega
    have hip : ix P i + 1 < (P ++ M).length := ix_lt.mpr hs
    have ht (q : Nat) (hq : q < M.length) :
        col (P ++ M) (ix P q) =
          (entry (P ++ M) 0 (ix P m)+1, entry M 1 i,
            entry (P ++ M) 2 (ix P m)+1) ↔
        col M q = (entry M 0 m + 1, entry M 1 i, entry M 2 m + 1) := by
      rw [cx hq, ex0 hm', ex2 hm']
    obtain ⟨p,hp⟩ := par0_some_of (M := M) (show 0 < i by omega)
      (by rw [h.e00]; exact Nat.pos_of_ne_zero (fun e => hi1 (h.r01 i e)))
    have hpi := par_lt _ _ _ _ hp
    have he1 := not_or.mp he
    simp only [upg, ex1 hi, ex2 hi, if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨
      ix P i + 1 = (P ++ M).length) by omega),
      if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨ i+1 = M.length) by omega),
      (par1 hi).mpr hm, hm]
    simp only [← ix_succ, par1 hs, ht _ hs]
    split
    · simp [ix_inj.eq_iff]
    rw [(par0 hi).mpr hp,hp]
    refine climb_iff ?_ (by omega) hj (by rw [ix_succ]; have := ix_mono (P := P) |>.mpr hpi; omega)
      (by omega)
    intro q hq
    simp only [par1 hq, ht _ hq, ex0 hq, ex0 hs]
  · constructor
    · intro hu; exact (hs (ix_lt.mp (upg_succ_lt hu))).elim
    · intro hu; exact (hs (upg_succ_lt hu)).elim

theorem upgrade (h : SInvX M) (hi : i < M.length) :
    upg (P ++ M) (ix P i) = (upg M i).map (ix P) := by
  cases hu : upg M i with
  | some j => exact (upgrade_iff h hi (upg_lt hi hu)).mpr hu
  | none =>
    cases he : upg (P ++ M) (ix P i) with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,hj,_⟩ := upg_spec he
      have h1 := (upg_e12 he).1
      rw [ex1 hi] at h1
      obtain ⟨p,hp⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero h1)
      rw [(par1 hi).mpr hp] at hm
      cases hm
      have hl := par_lt _ _ _ _ hj
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show P.length ≤ j by unfold ix at hl; omega)
      have e : j = ix P k := hk
      rw [e] at he
      have he' := (upgrade_iff h hi (ix_lt.mp (upg_lt (ix_lt.mpr hi) he))).mp he
      rw [hu] at he'; contradiction

theorem is_upgrade (h : SInvX M) (hi : i < M.length) :
    isUpg (P ++ M) (ix P i) = isUpg M i := by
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
      rw [ex2 hi]
      exact (z0ok_of h.r01 h.r12 0 hi h.e00).2
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    have e : j = ix P k := hk
    rw [e] at hu hj
    exact ⟨k, ix_lt.mp hj, (upgrade_iff h (ix_lt.mp hj) hi).mp hu⟩
  · rintro ⟨j,hj,hu⟩
    exact ⟨ix P j, ix_lt.mpr hj, (upgrade_iff h hj hi).mpr hu⟩

theorem kids (P M : Mat) (i : Nat) :
    children (P ++ M) (ix P i) = (children M i).map (ix P) := by
  exact Blocks.kids P M i

theorem bump_iff (hi : i < M.length) (hj : j < M.length) :
    col (P ++ M) (ix P j) = bump (P ++ M) (ix P i) ↔ col M j = bump M i := by
  rw [bump, cx hj, ex0 hi, ex1 hi]
  rfl

theorem top_eq (hi : i < M.length) : topped (P ++ M) (ix P i) = topped M i := by
  unfold topped
  rw [kids,List.getLast?_map]
  cases he : (children M i).getLast? with
  | none => rfl
  | some j => simp [bump_iff hi (mem_children (List.mem_of_getLast? he)).2]

def inside (P : Mat) (ρ : Valn) : Valn :=
  ⟨fun i => ρ.o (ix P i), fun i => ρ.v (ix P i)⟩

theorem inner {ρ : Valn} (h : SInvX M) (hc : Cons (P ++ M) ρ) :
    Cons M (inside P ρ) := by
  intro i hi
  obtain ⟨ho,hv⟩ := hc (ix P i) (ix_lt.mpr hi)
  constructor
  · rw [oRhs, kids, List.map_map] at ho
    have he : (children M i).map (cnt (P ++ M) ρ (ix P i) ∘ ix P) =
        (children M i).map (cnt M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      have hl := (mem_children hj).2
      simp only [Function.comp_apply, cnt, bump_iff hi hl, is_upgrade h hl, top_eq hl, inside]
    rw [he] at ho; exact ho
  · rw [vRhs, ex1 hi, ex2 hi] at hv
    rw [vRhs]
    by_cases hz : entry M 1 i = 0
    · rw [if_pos hz] at hv ⊢; exact hv
    obtain ⟨m,hm⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero hz)
    rw [if_neg hz, (par1 hi).mpr hm, vOpt, upgrade h hi, kids, List.map_map] at hv
    rw [if_neg hz,hm,vOpt]
    have he : (children M i).map (bumpTerm (P ++ M) ρ (ix P i) ∘ ix P) =
        (children M i).map (bumpTerm M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, bumpTerm, bump_iff hi (mem_children hj).2, kids, List.map_map]
      rfl
    rw [he] at hv
    cases hu : upg M i <;> rw [hu] at hv <;> exact hv


/-- At a single root the outer subscript is zero, even before proving OT. -/
theorem shape {ρ : Valn} (hc : Cons M ρ) (ha : Atomic M) (hs : Std M) :
    ∃ b, ρ.o 0 = psi z b z := by
  obtain ⟨hi,hz⟩ := mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs]; simp)
  obtain ⟨ho,hv⟩ := hc _ hi
  have hz' : ρ.v 0 = z := by rw [hv, vRhs, if_pos (e1_of_col hz)]
  rw [ho, oRhs, hz']
  simp only [sf]
  obtain ⟨b,hb⟩ := sp_z_form (sf (sumN ((children M 0).map (cnt M ρ 0)))) z
  rw [hb]; exact ⟨b,rfl⟩

theorem atom {ρ : Valn} (hc : Cons M ρ) (ha : Atomic M) (hs : Std M)
    (hn : M ≠ SRO) (ho : isOT (ρ.o 0) = true) : Roots M (ρ.o 0) := by
  obtain ⟨b,hb⟩ := shape hc ha hs
  apply Roots.atom ⟨ho,z,b,hb⟩
  intro P σ r hσ _
  obtain ⟨_,hr⟩ := rk_std hs hn
  have hh := cons_unique (inner ((sInvX_std' hs).resolve_left hn) hσ) hc hr
  rw [ha.roots_eq hs, List.map_singleton, List.cons.injEq]
  exact ⟨(hh _ (List.length_pos_iff.mpr ha.1)).1,rfl⟩

def valuation (M : Mat) := rhsIt M (2 * M.length)

theorem consistent (hs : Std M) (hn : M ≠ SRO) : Cons M (valuation M) := by
  obtain ⟨r, hr⟩ := rk_std hs hn
  obtain ⟨q, hq, hlt⟩ := compress_rank hr
  intro i hi
  have ht := iter_stable hq (2 * M.length) i hi 1
  exact ⟨(ht.1 (hlt i hi true)).symm, (ht.2 (hlt i hi false)).symm⟩

theorem peak : Tree Tower.peak Tower.limit := by
  have h : Roots Tower.peak Tower.limit := by
    have ha : Atomic Tower.peak := by
      refine ⟨by decide, ?_⟩
      intro i hi hh
      change i < 3 at hh
      interval_cases i <;> decide
    have he : (valuation Tower.peak).o 0 = Tower.limit := by decide
    rw [← he]
    exact atom (consistent Tower.peak_std (by decide)) ha Tower.peak_std (by decide)
      (by rw [he]; decide)
  refine .node Tower.tower Tower.peak_std (by decide) h (fun n _ => Tower.child n)
    (fun n _ => Tower.tower_lt n) ?_
  intro y hy hl
  obtain ⟨n,hn⟩ := Tower.below hy hl
  exact ⟨n,hn.le⟩


theorem certified_local {A : trio.State} (h : Certified A.1) : Remaining.Local A := by
  refine ⟨h.data.2.2.ot,?_⟩
  rintro _ ⟨he,n,rfl⟩
  exact (h.child he n).2

def Earlier (A : trio.State) : Prop :=
  ∀ B, TransGen trio.Rel B A → Certified B.1

theorem certify {A : trio.State} (ih : Earlier A) (ha : Atomic A.1)
    (ho : isOT ((valuation A.1).o 0) = true) (hb : Remaining.At A.1) :
    Certified A.1 := by
  have hv := atom (consistent A.2.1 A.2.2) ha A.2.1 A.2.2 ho
  have hr : Roots A.1 (evaluate A.1) := by rw [hv.value A.2.1 A.2.2]; exact hv
  refine .node (fun n => evaluate (expand A.1 n)) A.2.1 A.2.2 hr
    (fun n he => ih (trio.step A n) (.single ⟨he,n,rfl⟩)) ?_ ?_
  · intro i he
    obtain ⟨n,hn,_,hl⟩ := hb.2 i
    have hs : trio.Rel (trio.step A n) A := ⟨he,n,rfl⟩
    exact lt_of_le_of_lt (Remaining.prefix_le (fun B h => certified_local (ih B h)) hs
      (expansion_reach A (show i ≤ n by omega))) hl
  · intro y hy hl
    have hn := (lt_of_le_of_lt (z_le _) hl).ne'
    have ht := val_lt_Om1 (evaluate_val A.2.1 A.2.2)
    rcases cof_of_lt_Om1 _ hb.1 ht hn with h|h
    · obtain ⟨n,_,he,_⟩ := hb.2 0
      exact ⟨n,le_trans (le_fs_of_cof_succ h hl _) he⟩
    · obtain ⟨k,hk⟩ := fs_cof_omega _ hb.1 h y hy hl
      obtain ⟨n,_,he,_⟩ := hb.2 k
      exact ⟨n,le_trans hk.le he⟩

theorem induction_step {A : trio.State} (ih : Earlier A)
    (h : Atomic A.1 → TRIO.seqlex Tower.peak A.1 → Certified A.1) :
    Certified A.1 := by
  by_cases hl : TRIO.seqlex Tower.peak A.1
  · rcases family A.2.1 A.2.2 with he | ⟨B,C,hb,he,hf⟩
    · rw [he]; exact Tree.two (Interval.high_step 0)
    by_cases hz : C.1 = []
    · rw [hz,List.append_nil] at he
      exact h (he.symm ▸ hb) hl
    exact hf (ih B (Interval.reach_lex A B hb.1 (by rw [he]; exact TRIO.seqlex_prefix hz _)))
  exact peak.path Tower.top rfl ((Tower.segment.inside_iff Tower.contains_high A).mpr hl)

def Complete := ∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a

theorem complete (h : ∀ A : trio.State, Certified A.1) : Complete := by
  apply Tower.rank_inverse_iff_above.mpr
  intro A _ hn
  have he : A.1 ≠ [] := fun e => hn (by rw [e]; rfl)
  exact Stack.bounds (h A).cut (A := A) .refl he

theorem all_of_atomic
    (h : ∀ A : trio.State, Earlier A → Atomic A.1 → TRIO.seqlex Tower.peak A.1 →
      isOT ((valuation A.1).o 0) = true ∧ Remaining.At A.1) :
    ∀ A : trio.State, Certified A.1 := by
  intro A
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    apply induction_step ih
    intro ha hl
    obtain ⟨ho,hb⟩ := h A ih ha hl
    exact certify ih ha ho hb

theorem complete_of_atomic
    (h : ∀ A : trio.State, Earlier A → Atomic A.1 → TRIO.seqlex Tower.peak A.1 →
      isOT ((valuation A.1).o 0) = true ∧ Remaining.At A.1) : Complete :=
  complete (all_of_atomic h)

end Ytosk.Inverse.Forest

#print axioms Ytosk.Inverse.Forest.family
#print axioms Ytosk.Inverse.Forest.inner
#print axioms Ytosk.Inverse.Forest.peak
#print axioms Ytosk.Inverse.Forest.complete_of_atomic
