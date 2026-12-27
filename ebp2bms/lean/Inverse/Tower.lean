import Inverse.Lift

/-! # Inverting through psi_0(Omega_omega + Omega_1)

Shifting a whole standard three-row matrix inside (000)(111) preserves its
internal calls, including upgrade targets. This lets us iterate the lift
over all finite towers. The two conventions for the fundamental sequence
at the endpoint are compared in `peak_fs` and `converted_step`.
-/
namespace Ytosk.Inverse.Tower
open T Relation Witness
open Stack (Roots Tree)
open Lift (pack wrap up ix lastIdx)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

def peak : Mat := [(0,0,0),(1,1,1),(1,1,0)]
def limit : T := psi z (app Lift.W (Om one)) z

variable {P M : Mat} {i j k : Nat}

theorem ex0 (hi : i < M.length) : entry (P ++ pack M) 0 (ix P i) = entry M 0 i + 1 := by
  rw [ix, Blocks.ent_right, Lift.p0 hi]
theorem ex1 (hi : i < M.length) : entry (P ++ pack M) 1 (ix P i) = entry M 1 i := by
  rw [ix, Blocks.ent_right, Lift.p1 hi]
theorem ex2 (hi : i < M.length) : entry (P ++ pack M) 2 (ix P i) = entry M 2 i := by
  rw [ix, Blocks.ent_right, Lift.p2 hi]
theorem cx (hi : i < M.length) : col (P ++ pack M) (ix P i) = up (col M i) := by
  rw [ix, Blocks.col_right, Lift.pcol hi]

theorem ix_lt : ix P i < (P ++ pack M).length ↔ i < M.length := by
  simp [ix, Lift.len]
theorem ix_inj : Function.Injective (ix P) := fun _ _ h => by unfold ix at h; omega
theorem ix_mono : ix P i < ix P j ↔ i < j := by simp [ix]
theorem ix_succ (P : Mat) (i : Nat) : ix P (i+1) = ix P i + 1 := rfl

theorem par1 (hi : i < M.length) :
    par (P ++ pack M) 1 (ix P i) = some (ix P j) ↔ par M 1 i = some j := by
  rw [par1_iff _ (ix_lt.mpr hi)]
  unfold ix
  rw [TRIO.nextrel1_append_right, ← par1_iff _ (by rw [Lift.len]; omega)]
  exact Lift.par1 hi

theorem par0 (hi : i < M.length) :
    par (P ++ pack M) 0 (ix P i) = some (ix P j) ↔ par M 0 i = some j := by
  rw [par0_iff _ (ix_lt.mpr hi)]
  unfold ix
  rw [TRIO.nextrel0_append_right, ← par0_iff _ (by rw [Lift.len]; omega)]
  exact Lift.par0 hi

theorem path (hi : i < M.length) :
    ReflTransGen (StepRel (par (P ++ pack M) 0)) (ix P j) (ix P i) ↔
    ReflTransGen (StepRel (par M 0)) j i := by
  have he : TRIO.le0 (P ++ pack M) (ix P j) (ix P i) ↔ TRIO.le0 M j i := by
    rw [ix, ix, TRIO.le0_append_right, pack, ← show highM.1.length = 2 by rfl,
      TRIO.le0_append_right, Lift.le0]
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
    climb (par (P ++ pack M) 0) f a (some (ix P i)) = some (ix P j) ↔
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
    have hq : P.length+2 ≤ q := by unfold ix at hl; omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [Nat.add_assoc] at hp hl ⊢
    have hp' := (path (P := P) (j := k) hi).mp hp
    have := stepRel_rtg_le _ (par_lt _ _) hp'
    change f (ix P k) = false
    rw [hfg k (by omega)]
    exact h _ hp' (ix_mono.mp hl)

theorem up_inj : Function.Injective up := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [up] using h

/-- Both possible sources of an upgrade (next column and ancestor)
are preserved, including the order in which they are tested. -/
theorem upgrade_iff (h : SInvX M) (hi : i < M.length) (hj : j < M.length) :
    upg (P ++ pack M) (ix P i) = some (ix P j) ↔ upg M i = some j := by
  by_cases hs : i+1 < M.length
  · by_cases he : entry M 1 i = 0 ∨ entry M 2 i = 1
    · simp only [upg, ex1 hi, ex2 hi]
      rcases he with e | e <;> simp [e]
    have hi1 : entry M 1 i ≠ 0 := fun e => he (.inl e)
    obtain ⟨m,hm⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero hi1)
    have hl := par_lt _ _ _ _ hm
    have hm' : m < M.length := by omega
    have hip : ix P i + 1 < (P ++ pack M).length := ix_lt.mpr hs
    have ht (q : Nat) (hq : q < M.length) :
        col (P ++ pack M) (ix P q) =
          (entry (P ++ pack M) 0 (ix P m)+1, entry M 1 i,
            entry (P ++ pack M) 2 (ix P m)+1) ↔
        col M q = (entry M 0 m + 1, entry M 1 i, entry M 2 m + 1) := by
      rw [cx hq, ex0 hm', ex2 hm']
      simp [up, Prod.ext_iff]
    obtain ⟨p,hp⟩ := par0_some_of (M := M) (show 0 < i by omega)
      (by rw [h.e00]; exact Nat.pos_of_ne_zero (fun e => hi1 (h.r01 i e)))
    have hpi := par_lt _ _ _ _ hp
    have he1 := not_or.mp he
    simp only [upg, ex1 hi, ex2 hi, if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨
      ix P i + 1 = (P ++ pack M).length) by omega),
      if_neg (show ¬ (entry M 1 i = 0 ∨ entry M 2 i = 1 ∨ i+1 = M.length) by omega),
      (par1 hi).mpr hm, hm]
    simp only [← ix_succ, par1 hs, ht _ hs]
    split
    · simp [ix_inj.eq_iff]
    rw [(par0 hi).mpr hp,hp]
    refine climb_iff ?_ (by omega) hj (by rw [ix_succ]; have := ix_mono (P := P) |>.mpr hpi; omega)
      (by omega)
    intro q hq
    simp only [par1 hq, ht _ hq, ex0 hq, ex0 hs, Nat.add_lt_add_iff_right]
  · constructor
    · intro hu; exact (hs (ix_lt.mp (upg_succ_lt hu))).elim
    · intro hu; exact (hs (upg_succ_lt hu)).elim

theorem upgrade (h : SInvX M) (hi : i < M.length) :
    upg (P ++ pack M) (ix P i) = (upg M i).map (ix P) := by
  cases hu : upg M i with
  | some j => exact (upgrade_iff h hi (upg_lt hi hu)).mpr hu
  | none =>
    cases he : upg (P ++ pack M) (ix P i) with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,hj,_⟩ := upg_spec he
      have h1 := (upg_e12 he).1
      rw [ex1 hi] at h1
      obtain ⟨p,hp⟩ := par1_exists h.e00 h.r01 (Nat.pos_of_ne_zero h1)
      rw [(par1 hi).mpr hp] at hm
      cases hm
      have hl := par_lt _ _ _ _ hj
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show P.length+2 ≤ j by unfold ix at hl; omega)
      have e : j = ix P k := hk.trans (Nat.add_assoc _ _ _)
      rw [e] at he
      have he' := (upgrade_iff h hi (ix_lt.mp (upg_lt (ix_lt.mpr hi) he))).mp he
      rw [hu] at he'; contradiction

theorem is_upgrade (h : SInvX M) (hi : i < M.length) :
    isUpg (P ++ pack M) (ix P i) = isUpg M i := by
  apply Bool.eq_iff_iff.mpr
  simp only [isUpg, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hu⟩
    obtain ⟨_,_,_,_,he⟩ := upg_spec hu
    have hl : P.length+2 ≤ j := by
      by_contra hn
      have he' : j = P.length+1 := by unfold ix at he; rcases he with he | ⟨_,he⟩ <;> omega
      subst j
      exact (upg_e12 hu).2 (by rw [Blocks.ent_right]; rfl)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    have e : j = ix P k := hk.trans (Nat.add_assoc _ _ _)
    rw [e] at hu hj
    exact ⟨k, ix_lt.mp hj, (upgrade_iff h (ix_lt.mp hj) hi).mp hu⟩
  · rintro ⟨j,hj,hu⟩
    exact ⟨ix P j, ix_lt.mpr hj, (upgrade_iff h hj hi).mpr hu⟩

theorem kids (P M : Mat) (i : Nat) :
    children (P ++ pack M) (ix P i) = (children M i).map (ix P) := by
  rw [ix, Blocks.kids, Lift.kids, List.map_map]; rfl

theorem bump_iff (hi : i < M.length) (hj : j < M.length) :
    col (P ++ pack M) (ix P j) = bump (P ++ pack M) (ix P i) ↔ col M j = bump M i := by
  rw [bump, cx hj, ex0 hi, ex1 hi]
  simp [up, Prod.ext_iff, bump]

theorem top_eq (hi : i < M.length) : topped (P ++ pack M) (ix P i) = topped M i := by
  unfold topped
  rw [kids,List.getLast?_map]
  cases he : (children M i).getLast? with
  | none => rfl
  | some j => simp [bump_iff hi (mem_children (List.mem_of_getLast? he)).2]

def inside (P : Mat) (ρ : Valn) : Valn :=
  ⟨fun i => ρ.o (ix P i), fun i => ρ.v (ix P i)⟩

theorem inner {ρ : Valn} (h : SInvX M) (hc : Cons (P ++ pack M) ρ) :
    Cons M (inside P ρ) := by
  intro i hi
  obtain ⟨ho,hv⟩ := hc (ix P i) (ix_lt.mpr hi)
  constructor
  · rw [oRhs, kids, List.map_map] at ho
    have he : (children M i).map (cnt (P ++ pack M) ρ (ix P i) ∘ ix P) =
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
    have he : (children M i).map (bumpTerm (P ++ pack M) ρ (ix P i) ∘ ix P) =
        (children M i).map (bumpTerm M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, bumpTerm, bump_iff hi (mem_children hj).2, kids, List.map_map]
      rfl
    rw [he] at hv
    cases hu : upg M i <;> rw [hu] at hv <;> exact hv

theorem root_par (hm : SInvX M) (hi : i < M.length) :
    par (pack M) 0 (2+i) = some 0 ↔ col M i = (0,0,0) := by
  rw [par0_spec, Lift.p0 hi]
  constructor
  · rintro ⟨_, _, hc⟩
    have h : entry M 0 i + 1 ≤ 1 := hc 1 (by decide) (by omega)
    have he : entry M 0 i = 0 := by omega
    obtain ⟨h1,h2⟩ := (z0ok_of hm.r01 hm.r12) _ hi he
    exact Prod.ext he (Prod.ext h1 h2)
  · intro hc
    rw [e0_of_col hc]
    refine ⟨by omega, by exact Nat.zero_lt_one, ?_⟩
    intro j hj hj'
    by_cases h : j = 1
    · subst j; exact le_refl 1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [Lift.p0 (by omega)]; omega

theorem first_leaf (hm : SInvX M) : children (pack M) 1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have := par_lt _ _ _ _ hp
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [Lift.len] at hl
  have hi : i < M.length := by omega
  cases he : par M 0 i with
  | none =>
    rw [(root_par hm hi).mpr (col_zero_of_top (z0ok_of hm.r01 hm.r12) hm.e00 hi he)] at hp; contradiction
  | some k => rw [(Lift.par0 hi).mpr he] at hp; have := Option.some.inj hp; omega

theorem root_kids (hm : SInvX M) :
    children (pack M) 0 = 1 :: (roots M).map (fun i => 2+i) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)⟩
    intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; omega
  intro i
  rw [mem_children_iff, Lift.len, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨hi, hp⟩
    have := par_lt _ _ _ _ hp
    by_cases he : i = 1
    · exact .inl he
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    exact .inr ⟨j, mem_roots.mpr ⟨by omega,(root_par hm (by omega)).mp hp⟩,rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨by omega, rfl⟩
    obtain ⟨hl,hc⟩ := mem_roots.mp hj
    exact ⟨by omega, (root_par hm hl).mpr hc⟩

def tower : Nat → T
  | 0 => z
  | n+1 => wrap (tower n)

theorem growth (n : Nat) {x : T} (hx : x ≤ tower n) : x < wrap x := by
  induction n generalizing x with
  | zero =>
    rw [show x = z from le_antisymm hx (z_le x)]; exact z_lt_psi _ _ _
  | succ n ih =>
    rcases le_or_gt x (tower n) with h | h
    · exact ih h
    · exact lt_of_le_of_lt hx (Lift.wrap_lt h)

theorem wrap_ot {x : T} (hot : isOT x = true) (hg : x < wrap x) :
    isOT (wrap x) = true := by
  have ha : isOT (app Lift.W x) = true := by
    apply isOT_app_of (by decide) hot
    intro q hq
    rw [show q = Lift.W from List.mem_singleton.mp hq]
    exact le_trans (head_le_of_lt hg) (by unfold wrap head Lift.W; exact
      (psi_lt_psi.mpr (Or.inl (z_lt_psi _ _ _))).le)
  refine isOT_psi_iff.mpr ⟨rfl, ha, rfl, z_le _, ?_⟩
  intro g hg'
  rw [comps_app] at hg'
  rcases List.mem_append.mp hg' with h | h
  · exact lt_of_lt_of_le (comps_lt (a := z) (b := Lift.W) (c := z) (by decide) g h)
      (le_app_self _ _)
  cases x with
  | z => simp [comps] at h
  | psi a b c =>
    have hh := lt_of_le_of_lt (head_le_self _) hg
    change psi a b z < psi z (app Lift.W _) z at hh
    rcases psi_lt_psi.mp hh with h1 | ⟨rfl,h1⟩ | ⟨_,_,h1⟩
    · exact (not_lt_z _ h1).elim
    · exact lt_of_le_of_lt (comps_tail_le hot (le_refl (psi z b z)) g h) h1
    · exact (not_lt_z _ h1).elim

theorem root_sum {x : T} (hr : Roots M x) (hg : x < wrap x) :
    sumN (Lift.W :: summands x) = app Lift.W x := by
  have hh : head x ≤ Lift.W := le_trans (head_le_of_lt hg)
    (by unfold wrap head Lift.W; exact (psi_lt_psi.mpr (Or.inl (z_lt_psi _ _ _))).le)
  have hw : Single Lift.W := ⟨by decide, _, _, rfl⟩
  have hd : (Lift.W :: summands x).Pairwise (fun a b => b ≤ a) :=
    List.pairwise_cons.mpr ⟨fun q hq => le_trans (summands_le_head hr.ot q hq) hh, hr.dec⟩
  apply eq_of_summands
  rw [(sumN_dec _ (by simpa using And.intro hw hr.single) hd).2, summands_app]
  rfl

theorem atom {x : T} (ht : Tree M x) (hg : x < wrap x) : Roots (pack M) (wrap x) := by
  have ⟨hs, hn, hr⟩ := ht.data
  have hot := wrap_ot hr.ot hg
  apply Roots.atom ⟨hot, _, _, rfl⟩
  intro P ρ r hc _
  rw [Lift.p_roots, List.map_singleton, Nat.add_zero]
  congr 1
  let L := P.length
  let A := P ++ pack M
  have h := (sInvX_std' hs).resolve_left hn
  have hl : A.length = L + (2 + M.length) := by
    rw [show A = _ from rfl, List.length_append, Lift.len]
  have e0 : col A L = (0,0,0) := Blocks.col_right P (pack M) 0
  have e1 : col A (L+1) = (1,1,1) := Blocks.col_right P (pack M) 1
  have h0 : par A 0 (L+1) = some L :=
    (par0_spec _).mpr ⟨by omega, by rw [e0_of_col e0, e0_of_col e1]; decide, fun _ h j => by omega⟩
  have h1 : par A 1 (L+1) = some L := by
    rw [par, h0, climb, if_pos (by rw [e1_of_col e0, e1_of_col e1]; decide)]
  have hu : isUpg A (L+1) = false := by
    simp only [isUpg, List.any_eq_false, List.mem_range]
    intro j hj
    rw [decide_eq_true_eq]
    intro he
    obtain ⟨m, hm, hk, _⟩ := upg_spec he
    rw [h1] at hk; cases hk
    have := par_lt _ _ _ _ hm
    obtain ⟨ha, hb⟩ := upg_e12 he
    by_cases hj1 : j = L+1
    · subst j; exact hb (e2_of_col e1)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show L+2 ≤ j by omega)
    rw [Nat.add_assoc] at hi
    have hi' : i < M.length := by omega
    rw [hi] at ha hm
    change entry (P ++ pack M) 1 (P.length+(2+i)) ≠ 0 at ha
    rw [Blocks.ent_right, Lift.p1 hi'] at ha
    obtain ⟨p,hp⟩ := par1_exists h.e00 h.r01 (j := i) (by omega)
    have heq := (Lift.ppar1 P hi' hp).symm.trans hm
    have := Option.some.inj heq
    unfold ix at this; unfold L at this; omega
  have hv : ρ.v L = z := by
    have := (hc L (by change L < A.length; omega)).2
    rw [vRhs, if_pos (e1_of_col e0)] at this
    exact this
  have hleaf : children A (L+1) = [] := by
    unfold A L; rw [Blocks.kids, first_leaf h]; rfl
  have hfirst : cnt A ρ L (L+1) = Lift.W := by
    obtain ⟨ho,hv'⟩ := hc (L+1) (by change L+1 < A.length; omega)
    change ρ.v _ = vRhs A _ _ at hv'
    change ρ.o _ = oRhs A _ _ at ho
    rw [vRhs, e1_of_col e1, e2_of_col e1, if_neg (by decide), if_neg (by decide),
      h1, vOpt, hv, hleaf] at hv'
    rw [oRhs, hv', hleaf] at ho
    rw [cnt, e1, hu, bump, e0_of_col e0, e1_of_col e0, if_neg (by decide), if_neg (by simp), ho]
    simp only [List.map_nil]; decide +kernel
  have hh : (children A L).map (cnt A ρ L) = Lift.W :: summands x := by
    have e : children A L = (children (pack M) 0).map (fun i => L+i) := Blocks.kids P (pack M) 0
    rw [e, root_kids h, List.map_cons, List.map_cons, hfirst, List.map_map, List.map_map]
    congr 1
    obtain ⟨rk,hk⟩ := rk_std hs hn
    rw [← hr.eq [] (inside P ρ) rk (inner h hc) hk]
    apply List.map_congr_left
    intro i hi
    obtain ⟨hi',hz⟩ := mem_roots.mp hi
    change cnt (P ++ pack M) ρ L (ix P i) = _
    rw [Lift.clean (by rw [ex2 hi', e2_of_col hz])]
    simp [inside]
  have ho : ρ.o L = oRhs A ρ L := (hc _ (by change L < A.length; omega)).1
  rw [ho, oRhs, hv, hh, root_sum hr hg]
  exact sf_ot hot

open Lift (len p0 p1 p2)

theorem e2 (h : i < M.length) : TRIO.entry (M.map up) 2 i = TRIO.entry M 2 i :=
  congrArg (fun a => a.2.2) (Lift.up_col h)

theorem le1 (M : Mat) : TRIO.le1 (M.map up) = TRIO.le1 M := by
  funext a b; simp only [TRIO.le1, Lift.next1, List.length_map]

theorem next2 (M : Mat) : TRIO.nextrel2 (M.map up) = TRIO.nextrel2 M := by
  funext a b; apply propext
  unfold TRIO.nextrel2
  simp only [List.length_map, le1]
  by_cases ha : a < M.length
  · by_cases hb : b < M.length
    · rw [e2 ha, e2 hb]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun c =>
          imp_congr_right fun hc => ?_
      rw [e2 hc.2.1]
    · simp [hb]
  · simp [ha]

theorem par2 (hi : i < M.length) :
    par (pack M) 2 (2+i) = some (2+j) ↔ par M 2 i = some j := by
  rw [par2_iff _ (by rw [len]; omega), par2_iff _ hi]
  exact (TRIO.nextrel2_append_right highM.1 (M.map up) j i).trans (by rw [next2])

theorem gexp {r l : Nat} (h : r+l ≤ M.length) (d e n : Nat) :
    TRIO.gexp (pack M) (2+r) l d e n = pack (TRIO.gexp M r l d e n) := by
  have he (k : Nat) : TRIO.gcopy (pack M) (2+r) l d e k =
      (TRIO.gcopy M r l d e k).map up := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hl : j < l := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul,
      ← entry_eq, Nat.add_assoc]
    have h' : r+j < M.length := by omega
    have hg : TRIO.le1 (pack M) (2+r) (2+(r+j)) ↔ TRIO.le1 M r (r+j) := by
      rw [pack, ← show highM.1.length = 2 by rfl,
        TRIO.le1_append_right, le1]
    simp only [p0 h', p1 h', p2 h']
    unfold up
    split_ifs <;> simp only [List.getElem_range', Nat.one_mul, Nat.add_assoc, hg] at * <;>
      first | contradiction | (simp; omega)
  rw [TRIO.gexp, Lift.take, TRIO.gexp]
  simp only [TRIO.gcopies, he]
  simp only [pack, List.map_append, List.map_flatMap, List.append_assoc]

theorem expansion_data (hI : SInvX M) (hne : M ≠ []) (hcol : col M (lastIdx M) ≠ (0,0,0)) :
    ∃ r d e, r < lastIdx M ∧ (∀ n, expand M n = TRIO.gexp M r (lastIdx M-r) d e n) ∧
      ∀ n, expand (pack M) n = pack (expand M n) := by
  unfold lastIdx at *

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
  have hl : (pack M).length-1 = 2+(M.length-1) := by rw [len]; omega
  have ht' : TRIO.srow (pack M) ((pack M).length-1) = TRIO.srow M (M.length-1) := by
    unfold TRIO.srow
    simp only [hl, ← entry_eq, p1 hi, p2 hi]; rfl
  obtain ⟨r,hr⟩ := parLast_of hI.e00 hI.r01 hI.r12 hcol
  have hp : par (pack M) (TRIO.srow (pack M) ((pack M).length-1)) ((pack M).length-1) =
      some (2+r) := by
    rw [ht',hl]
    unfold TRIO.srow at hr ⊢
    split at hr
    · rename_i hb; rw [if_pos hb]; exact (par2 hi).mpr hr
    · rename_i hb; rw [if_neg hb]
      split at hr
      · rename_i ha; rw [if_pos ha]; exact (Lift.par1 hi).mpr hr
      · rename_i ha; rw [if_neg ha]; exact (Lift.par0 hi).mpr hr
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
    have := hh.1; rw [hl, ← entry_eq, p0 hi] at this; omega) hp, ht', hl,
    Nat.add_sub_add_left, he]
  simp only [← entry_eq, p0 hi,p0 hr',p1 hi,p1 hr',Nat.add_sub_add_right]
  exact gexp (by omega) d e n

theorem zero_step (hm : SInvX M) (hne : M ≠ []) (hz : col M (lastIdx M) = (0,0,0)) (n : Nat) :
    expand (pack M) n = (List.range n).flatMap (fun _ => pack (expand M 0)) := by
  have hh := List.length_pos_iff.mpr hne
  have hl : (pack M).length-1 = 2+lastIdx M := by rw [len, lastIdx]; omega
  have hc : col (pack M) ((pack M).length-1) = (1,0,0) := by
    rw [hl, Lift.pcol (by unfold lastIdx; omega), hz]; rfl
  have ht : TRIO.srow (pack M) ((pack M).length-1) = 0 := by
    unfold TRIO.srow; rw [← entry_eq, ← entry_eq, e2_of_col hc, e1_of_col hc]; rfl
  rw [expand_eq_gexp_t0 _ n (by rw [len]; omega) (fun h => by
    have he := h.1; rw [← entry_eq, e0_of_col hc] at he; contradiction)
    (r := 0) (by rw [ht, hl]; exact (root_par hm (by unfold lastIdx; omega)).mpr hz) ht]
  have he (k : Nat) : TRIO.gcopy (pack M) 0 ((pack M).length-1-0) 0 0 k = pack (expand M 0) := by
    rw [expand_zero_last hne hz, ← Lift.take, ← show (pack M).length-1 = 2+(M.length-1) from hl]
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hk : j < (pack M).length := by simp at hj'; omega
    unfold TRIO.gcopy
    simp only [List.getElem_take, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
      Nat.mul_zero, ite_self, Nat.add_zero, ← entry_eq, ← col_eq_entries]
    simp [col, List.getD_eq_getElem?_getD, hk]
  simp only [TRIO.gexp, TRIO.gcopies, List.take_zero, List.nil_append, he]

variable {x : T}

theorem val (h : Tree M x) : Val M x := by
  rw [← h.eval]; exact evaluate_val h.data.1 h.data.2.1

theorem inv (h : Tree M x) : SInvX M :=
  (sInvX_std' h.data.1).resolve_left h.data.2.1

/-- A nonzero final column admits arbitrarily many distinct, increasing expansions.
Thus the value cannot be a successor. -/
theorem limit_cof (h : Tree M x) (hn : M ≠ []) (hz : col M (lastIdx M) ≠ (0,0,0)) :
    x ≠ z ∧ cof x = .omega := by
  have hne : x ≠ z := (lt_of_le_of_lt (z_le _) (h.child hn 0).2).ne'
  refine ⟨hne, ?_⟩
  rcases cof_of_lt_Om1 _ h.data.2.2.ot (val_lt_Om1 (val h)) hne with hc | hc
  · let A := h.cut.last
    have hb : Remaining.At M := Stack.bounds h.cut (A := A) .refl hn
    obtain ⟨n,_,hh,_⟩ := hb.2 0
    rw [h.eval] at hh
    have he := le_trans (le_fs_of_cof_succ hc (h.child hn (n+1)).2 _) hh
    rcases reflTransGen_iff_eq_or_transGen.mp (expansion_reach A (Nat.le_succ n)) with eq | hr
    · have ee : (expand M (n+1)).length = (expand M n).length :=
        congrArg (fun X : trio.State => X.1.length) eq
      obtain ⟨r,d,e,hl,hex,_⟩ := expansion_data (inv h) hn hz
      unfold lastIdx at *
      rw [hex, hex, TRIO.gexp_length (by omega), TRIO.gexp_length (by omega), Nat.succ_mul] at ee
      omega
    · have hi : h.cut.Inside (trio.step A (n+1)) := h.cut.down .refl ⟨hn,_,rfl⟩
      exact absurd (h.cut.smaller hi hr (val (h.child hn (n+1)).1) (val (h.child hn n).1)) he.not_gt
  · exact hc

/-- Recursively lift a certified expansion tree below any finite tower. -/
theorem pack_tree (h : Tree M x) {k : Nat} (hk : x ≤ tower k)
    (hp : Std (pack M)) (hs : pack M ≠ SRO) : Tree (pack M) (wrap x) := by
  induction h with
  | @node M x f std ne roots kids lt cof ih =>
    have ht : Tree M x := .node f std ne roots kids lt cof
    have hr := atom ht (growth k hk)
    by_cases hn : M = []
    · subst M
      rw [← ht.eval]; exact Stack.line_tree 0
    have recstep (n : Nat) := ih n hn (le_trans (lt n hn).le hk)
    by_cases hz : col M (lastIdx M) = (0,0,0)
    · have he := zero_step (inv ht) hn hz
      have he1 : expand (pack M) 1 = pack (expand M 0) := by rw [he]; simp
      have h1 := Std.exp 1 hp
      have h2 := expand_ne_SRO hp 1
      rw [he1] at h1 h2
      have ht' := recstep 0 h1 h2
      have hx : Single (wrap (f 0)) := ⟨ht'.data.2.2.ot, _, _, rfl⟩
      have es : x = app (f 0) one := by
        have hc := val (kids 0 hn)
        rw [expand_zero_last hn hz] at hc
        exact val_zero_last hn hz (val ht) hc (kids 0 hn).data.2.2.ot
      have hc : Ytosk.cof (wrap x) = .omega := by
        rw [es, wrap, ← app_assoc, cof_succ_arg]
      have hf (n : Nat) : fs (wrap x) (natT n) = mulT (wrap (f 0)) n := by
        rw [es, wrap, ← app_assoc, fs_succ_arg]; rfl
      refine .node _ hp hs hr (fun n _ => Lift.copies_tree ht' hx hp he n) ?_ ?_
      · intro n _
        rw [← hf]
        exact (fs_ot_lt hr.ot ⟨isOT_natT n, by rw [hc]; exact ⟨_,rfl⟩⟩).2
      · intro y hy hl
        obtain ⟨j,hj⟩ := fs_cof_omega _ hr.ot hc y hy hl
        rw [hf] at hj
        exact ⟨j,hj.le⟩
    · obtain ⟨_,_,_,_,_,he⟩ := expansion_data (inv ht) hn hz
      refine .node (fun n => wrap (f n)) hp hs hr ?_ (fun n _ => Lift.wrap_lt (lt n hn)) ?_
      · intro n _
        have h1 := Std.exp n hp
        have h2 := expand_ne_SRO hp n
        rw [he] at h1 h2 ⊢
        exact recstep n h1 h2
      · intro y hy hl
        obtain ⟨hne,ho⟩ := limit_cof ht hn hz
        obtain ⟨t,hot,hlt,hle⟩ := Lift.wrapped_cof roots.ot hne ho hr.ot hy hl
        obtain ⟨n,hv⟩ := cof t hot hlt
        exact ⟨n, le_trans hle (Lift.wrap_le hv)⟩

theorem peak_std : Std peak := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  exact std_take (Std.exp 2 h3) 3 (by decide)

theorem peak_eval : evaluate peak = limit := by decide

theorem peak_step (n : Nat) : expand peak (n+1) = pack (expand peak n) := by
  change (List.range (n+1)).flatMap (fun a => [(0+a*1,0+a*0,0),(1+a*1,1+a*0,1)]) =
    highM.1 ++ ((List.range n).flatMap (fun a => [(0+a*1,0+a*0,0),(1+a*1,1+a*0,1)])).map up
  rw [Nat.add_comm n 1, List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  simp [up,highM,Nat.add_comm]

theorem peak_fs (n : Nat) : fs limit (natT n) = tower (n+1) := by
  have he (x : T) : fs (app Lift.W (Om one)) x = app Lift.W x := by
    rw [fs_app _ (by decide)]; rfl
  have hg : gam z (app Lift.W (Om one)) n = tower n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam, he, ih]; rfl
  unfold limit
  rw [fs_psi_diag (μ := z) (by decide) (by decide) (by decide), hg, he]
  rfl

theorem child (n : Nat) : Tree (expand peak n) (tower n) := by
  induction n with
  | zero => exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have h1 := Std.exp (n+1) peak_std
    have h2 := expand_ne_SRO peak_std (n+1)
    rw [peak_step] at h1 h2 ⊢
    exact pack_tree ih (k := n) le_rfl h1 h2

theorem tower_lt (n : Nat) : tower n < limit := by
  cases n with
  | zero => exact z_lt_psi _ _ _
  | succ n =>
    rw [← peak_fs]
    exact (fs_ot_lt (t := limit) (by decide) ⟨isOT_natT n, by
      rw [show cof limit = .omega by decide]; exact ⟨_,rfl⟩⟩).2

theorem below {y : T} (hy : isOT y = true) (hl : y < limit) : ∃ n, y < tower n := by
  obtain ⟨n,hn⟩ := fs_cof_omega limit (by decide) (by decide) y hy hl
  rw [peak_fs] at hn
  exact ⟨_,hn⟩

def top : trio.State := ⟨peak, peak_std, by decide⟩

def segment : Cut where
  last := top
  good B hr := by
    rcases hr.cases_tail with e | ⟨_,h,_,n,rfl⟩
    · subst B
      refine ⟨?_, ?_⟩
      · change isOT (evaluate peak) = true
        rw [peak_eval]; decide
      rintro _ ⟨_, n, rfl⟩
      change evaluate (expand peak n) < evaluate peak
      rw [peak_eval, (child n).eval]
      exact tower_lt n
    · exact (child n).cut.good B h
  covers B hr y hy hl := by
    rcases hr.cases_tail with e | ⟨_,h,_,n,rfl⟩
    · subst B
      change y < evaluate peak at hl
      rw [peak_eval] at hl
      obtain ⟨n,hn⟩ := below hy hl
      refine ⟨n, ?_⟩
      change y ≤ evaluate (expand peak n)
      rw [(child n).eval]
      exact hn.le
    · exact (child n).cut.covers B h y hy hl

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ limit := by
  change readTerm a.1 ≤ evaluate peak ↔ _
  rw [peak_eval]

theorem includes_lift {A : trio.State} (h : Lift.segment.Inside A) : segment.Inside A := by
  have e : trio.step top 2 = Lift.segment.last := rfl
  exact h.tail ⟨by change peak ≠ []; decide, 2, e.symm⟩

theorem extends_lift {x : Term} (h : Lift.segment.run? x = some M) :
    segment.run? x = some M := by
  obtain ⟨⟨A, e, ha⟩, hv⟩ := Lift.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A, e, includes_lift ha⟩, hv⟩

theorem contains_high : segment.Inside highM := includes_lift Lift.contains_high

def Packed (A : trio.State) := ∃ B : trio.State, B.1 = pack A.1 ∧ segment.Inside B

theorem packed_step {A B : trio.State} (hp : Packed A) (hr : trio.Rel B A) : Packed B := by
  obtain ⟨C,he,hc⟩ := hp
  obtain ⟨hne,n,rfl⟩ := hr
  have hi := (sInvX_std' A.2.1).resolve_left A.2.2
  have hn : C.1 ≠ [] := by rw [he]; intro h; cases h
  suffices ∃ k, expand (pack A.1) k = pack (expand A.1 n) by
    obtain ⟨k,hk⟩ := this
    refine ⟨trio.step C k, ?_, segment.down hc ⟨hn,k,rfl⟩⟩
    change expand C.1 k = _
    rw [he,hk]; rfl
  by_cases hz : col A.1 (lastIdx A.1) = (0,0,0)
  · refine ⟨1, ?_⟩
    rw [zero_step hi hne hz, expand_zero_last hne hz, expand_zero_last hne hz]; simp
  obtain ⟨_,_,_,_,_,eq⟩ := expansion_data hi hne hz
  exact ⟨n,eq n⟩

theorem packed_path {A B : trio.State} (h : ReflTransGen trio.Rel B A) :
    Packed A → Packed B := by
  induction h with
  | refl => exact id
  | tail _ hr ih => exact fun ha => ih (packed_step ha hr)

theorem child_inside (n : Nat) : segment.Inside (trio.step top n) :=
  segment.down .refl ⟨by change peak ≠ []; decide, n, rfl⟩

theorem pack_inside {A : trio.State} (h : TransGen trio.Rel A top) :
    Packed A ∧ Tree A.1 (evaluate A.1) := by
  have hn : A ≠ top := fun e => by
    subst A
    have hv := evaluate_val top.2.1 top.2.2
    exact lt_irrefl _ (segment.smaller .refl h hv hv)
  rcases h.to_reflTransGen.cases_tail with e | ⟨_,hp,_,n,rfl⟩
  · exact (hn e.symm).elim
  exact ⟨packed_path hp ⟨trio.step top (n+1), peak_step n, child_inside _⟩,
    (child n).path (trio.step top n) rfl hp⟩

def wrapTerm (t : Term) := Term.psi .nil (.cons Term.tw .nil t)

theorem run_wrap {a : Term} (h : segment.run? a = some M) (hl : readTerm a < limit) :
    segment.run? (wrapTerm a) = some (pack M) := by
  obtain ⟨⟨A,rfl,ha⟩,hv⟩ := segment.run_iff.mp h
  have he := val_unique hv (evaluate_val A.2.1 A.2.2)
  rw [he] at hl
  rcases reflTransGen_iff_eq_or_transGen.mp ha with e | h
  · subst A; change evaluate peak < limit at hl; rw [peak_eval] at hl
    exact (lt_irrefl _ hl).elim
  obtain ⟨⟨B,hb,hi⟩,ht⟩ := pack_inside h
  obtain ⟨n,hn⟩ := below ht.data.2.2.ot hl
  refine segment.run_iff.mpr ⟨⟨B,hb,hi⟩,?_⟩
  change Val _ (wrap (readTerm a))
  rw [he]
  exact val (pack_tree ht hn.le (hb ▸ B.2.1) (hb ▸ B.2.2))

theorem top_run : segment.run? (wrapTerm Term.tW) = some peak := by
  refine segment.run_iff.mpr ⟨⟨top,rfl,.refl⟩,?_⟩
  change Val peak limit
  rw [← peak_eval]
  exact evaluate_val peak_std (by decide)

theorem run_domain (a : Term) :
    (∃ N, segment.run? a = some N) ↔ isOT (readTerm a) = true ∧ readTerm a ≤ limit := by
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨⟨A,rfl,ha⟩,hv⟩ := segment.run_iff.mp h
    rw [val_unique hv (evaluate_val A.2.1 A.2.2), ← peak_eval]
    exact ⟨(segment.good A ha).1, segment.upper ha⟩
  · rintro ⟨hot,hl⟩
    have ht : a < Term.tW := (read_lt _ _).mp (lt_of_le_of_lt hl (by decide))
    let b : exbOT.State := ⟨a,(read_ot _).mp hot,ht⟩
    exact ⟨_,segment.run_spec ⟨b,(domain b).mpr hl⟩⟩

theorem inner_lt {t : T} (hot : isOT (wrap t) = true) (hl : wrap t < limit) : t < limit := by
  have hh : t < Om one := by
    apply lt_of_not_ge
    exact fun h => hl.not_ge (Lift.wrap_le h)
  cases t with
  | z => exact z_lt_psi _ _ _
  | psi a b c =>
    change psi a b c < psi one z z at hh
    rw [psi_lt_psi_z_iff] at hh
    have ha : a = z := by
      rcases hh with h | ⟨_,h⟩
      · exact le_of_lt_app_one z h |>.antisymm (z_le _)
      · exact (not_lt_z _ h).elim
    subst a
    have hb : b < app Lift.W (psi z b c) := by
      apply comps_lt hot
      rw [comps_app]
      exact List.mem_append_right _ (by simp [comps, show lt z z = false by rfl])
    exact lt_trans (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hb⟩)) hl

theorem wrap_domain {a : Term} (hne : a ≠ Term.tW) :
    (∃ N, segment.run? (wrapTerm a) = some N) ↔
    (∃ M, segment.run? a = some M) ∧ readTerm a < limit := by
  constructor
  · intro h
    obtain ⟨hot,hl⟩ := (run_domain _).mp h
    change isOT (wrap (readTerm a)) = true at hot
    change wrap (readTerm a) ≤ limit at hl
    have hlt : wrap (readTerm a) < limit := by
      apply lt_of_le_of_ne hl
      intro he
      apply hne
      apply read_inj
      change readTerm a = Om one
      rcases lt_trichotomy (readTerm a) (Om one) with h | h | h
      · exact ((Lift.wrap_lt h).ne he).elim
      · exact h
      · exact ((Lift.wrap_lt h).ne he.symm).elim
    have hi := inner_lt hot hlt
    exact ⟨(run_domain _).mpr ⟨isOT_app_right (isOT_arg hot),hi.le⟩,hi⟩
  · rintro ⟨⟨M,h⟩,hl⟩
    exact ⟨_,run_wrap h hl⟩

/-- The only exceptional argument is Omega_1, which gives the endpoint itself. -/
theorem run_eq (a : Term) : segment.run? (wrapTerm a) =
    if a = Term.tW then some peak
    else if readTerm a < limit then (segment.run? a).map pack else none := by
  by_cases he : a = Term.tW
  · subst a; rw [if_pos rfl]; exact top_run
  rw [if_neg he]
  by_cases hl : readTerm a < limit
  · rw [if_pos hl]
    cases ha : segment.run? a with
    | some M => exact run_wrap ha hl
    | none =>
      cases hn : segment.run? (wrapTerm a) with
      | none => rfl
      | some N =>
        obtain ⟨⟨_,h⟩,_⟩ := (wrap_domain he).mp ⟨_,hn⟩
        rw [ha] at h; contradiction
  · rw [if_neg hl]
    cases hn : segment.run? (wrapTerm a) with
    | none => rfl
    | some N => exact (hl ((wrap_domain he).mp ⟨_,hn⟩).2).elim

/-- Strip an arbitrary number of outer psi_0(Omega_omega + ...) constructors.
Only the remaining argument needs the general search. -/
def run? : Term → Option Mat
  | .cons .nil (.cons b .nil a) .nil =>
    if b = Term.tw then
      if a = Term.tW then some peak
      else if readTerm a < limit then (run? a).map pack else none
    else segment.run? (.cons .nil (.cons b .nil a) .nil)
  | a => segment.run? a

theorem run_spec (a : Term) : run? a = segment.run? a := by
  fun_induction run? a with
  | case1 => exact top_run.symm
  | case2 a he hl ih =>
    rw [ih]
    simpa only [if_neg he,if_pos hl] using (run_eq a).symm
  | case3 a he hl => simpa only [if_neg he,if_neg hl] using (run_eq a).symm
  | case4 | case5 => rfl

theorem run_tower (n : Nat) : run? (writeTerm (tower n)) = some (expand peak n) := by
  rw [run_spec]
  refine segment.run_iff.mpr ⟨⟨trio.step top n,rfl,child_inside n⟩,?_⟩
  rw [read_write]; exact val (child n)

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + Omega_1)"
  "拡張ブーフホルツの psi_0(W_w + W_1) 以下"
  "standard BM4 matrices through (000)(111)(110)"
  "(000)(111)(110) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex peak M ∧ Val M (readTerm a) := by
  rw [run_spec]; exact segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem raw_image (M : Mat) : (∃ a, segment.toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex peak M :=
  segment.raw_image contains_high M

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ limit ∨ ¬ TRIO.seqlex peak A.1) :
    run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 := by
  rw [run_spec]
  exact segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

theorem rank_of_run {a : Term} (h : run? a = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a := by
  rw [run_spec] at h
  exact segment.rank_of_run h

theorem rank_inverse_iff_above :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

/-! The two fundamental sequences at the endpoint have different seeds. -/

def fromOne : Nat → Term
  | 0 => Term.t1
  | n+1 => wrapTerm (fromOne n)

def endpoint : exbOT.State := ⟨wrapTerm Term.tW, by decide, by decide⟩

theorem exb_step (n : Nat) : (exbOT.step endpoint n).1 = fromOne (n+1) := by
  let B := Term.cons Term.tw .nil Term.tW
  have hf (a : Term) : Term.fs B a = .cons Term.tw .nil a := by
    unfold B
    rw [Term.fs, Term.fs_psi_nil_of_one (by decide : Term.dom Term.t1 = Term.t1)]
  have ht (k : Nat) : Term.tower .nil B k = fromOne k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Term.tower,hf,ih]; rfl
  have hz : Term.fs (Term.subOf (Term.dom B)) .nil = .nil := by
    rw [show Term.subOf (Term.dom B) = Term.t1 by decide, Term.fs]; rfl
  change Term.fs (.cons .nil B .nil) (Term.idx endpoint.1 n) = _
  rw [Term.idx, if_neg (by decide), Term.fs_numeral (by decide) (by decide)
    (by decide) (by decide), hz, ht, hf]
  rfl

theorem interleave (n : Nat) :
    tower n < readTerm (fromOne n) ∧ readTerm (fromOne n) < tower (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => exact ⟨Lift.wrap_lt ih.1, Lift.wrap_lt ih.2⟩

theorem odd (n : Nat) : segment.run? (fromOne n) = some (expand peak n ++ [(n,0,0)]) := by
  induction n with
  | zero =>
    apply extends_lift
    apply Lift.extends_stack
    apply Stack.extends_interval
    exact Interval.run_iff.mpr ⟨.inr (.diag 0), zeros_val 1⟩
  | succ n ih =>
    have h := run_wrap ih (lt_trans (interleave n).2 (tower_lt _))
    rw [peak_step, fromOne]
    simpa only [pack,List.map_append,List.append_assoc,List.map_cons,List.map_nil,up] using h

theorem converted_step (n : Nat) : run? (exbOT.step endpoint n).1 =
    some (expand peak (n+1) ++ [(n+1,0,0)]) := by
  rw [exb_step, run_spec, odd]

theorem peak_len (n : Nat) : (expand peak n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [peak_step,len,ih]; omega

theorem no_match (n m : Nat) : run? (exbOT.step endpoint n).1 ≠ some (expand peak m) := by
  rw [converted_step]
  intro h
  have he := congrArg List.length (Option.some.inj h)
  rw [List.length_append,peak_len,peak_len,List.length_singleton] at he
  omega


/-- For every index, converting the source approximant leaves precisely
one extra column. The zeroth BMS step removes it. -/
theorem delete_last (n : Nat) (h : run? (exbOT.step endpoint n).1 = some M) :
    (bmsAllL 2).step (asBms M) 0 = (bmsAllL 2).step (asBms peak) n := by
  have hs := (run_iff.mp h).1
  rw [← expand_bridge hs, ← expand_bridge peak_std]
  rw [converted_step] at h
  cases h
  rw [expand_one, List.length_append, List.length_singleton, Nat.add_sub_cancel, List.take_left]

theorem no_matching_index (n m : Nat) (h : run? (exbOT.step endpoint n).1 = some M) :
    asBms M ≠ (bmsAllL 2).step (asBms peak) m := by
  rw [← expand_bridge peak_std]
  intro he
  have e : M = expand peak (m+1) := toL_injective (congrArg Subtype.val he)
  exact no_match n (m+1) (e ▸ h)

#guard run? (wrapTerm Term.tW) == some peak
#guard run? (wrapTerm (wrapTerm Term.tW)) == none
#guard run? (wrapTerm high.1) == some Lift.cap
#guard run? (wrapTerm (wrapTerm high.1)) ==
  some [(0,0,0),(1,1,1),(1,0,0),(2,1,1),(2,0,0),(3,1,1)]
#guard run? (wrapTerm (.cons .nil (.psi Term.tw .nil) Term.t1)) ==
  some [(0,0,0),(1,1,1),(1,0,0),(2,1,1),(1,0,0)]
#guard run? (.cons .nil (.cons Term.tw .nil Term.tW) Term.t1) == none
#guard run? (writeTerm (tower 20)) == some (expand peak 20)
#guard run? (exbOT.step endpoint 1).1 == some (Lift.cap ++ [(2,0,0)])

#print axioms upgrade
#print axioms pack_tree
#print axioms peak_fs
#print axioms goals
#print axioms goalsAll
#print axioms extends_lift
#print axioms run_spec
#print axioms run_tower
#print axioms run_iff
#print axioms raw_image
#print axioms rank_val
#print axioms run_iff_rank
#print axioms rank_of_run
#print axioms rank_inverse_iff_above
#print axioms converted_step
#print axioms interleave
#print axioms delete_last
#print axioms no_matching_index

end Ytosk.Inverse.Tower
