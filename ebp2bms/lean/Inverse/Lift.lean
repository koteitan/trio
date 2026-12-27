import Inverse.Interface

/-! # The inverse through psi_0(Omega_omega + psi_0(Omega_omega))

A two-row suffix shifted up by one in the first row supplies the argument
after Omega_omega. At a nonzero last column expansion acts inside the
suffix. At a zero last column it repeats the whole preceding matrix.
-/

namespace Ytosk.Inverse.Lift
open T Relation Witness
open Stack (Tree Roots line_tree summit)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

def cap : Mat := [(0,0,0),(1,1,1),(1,0,0),(2,1,1)]
def W : T := psi wT z z
def wrap (t : T) := psi z (app W t) z
def bound := wrap Multiples.x
def up (a : Nat × Nat × Nat) := (a.1+1,a.2)
/-- Prepend (000)(111) and increase each first-row entry of the suffix by one. -/
def pack (M : Mat) : Mat := highM.1 ++ M.map up

variable {M : Mat} {i j : Nat}
theorem up_col (h : i < M.length) : col (M.map up) i = up (col M i) := by
  simp [col, List.getD_eq_getElem?_getD, h]

theorem e0 (h : i < M.length) : TRIO.entry (M.map up) 0 i = TRIO.entry M 0 i + 1 :=
  congrArg Prod.fst (up_col h)
theorem e1 (h : i < M.length) : TRIO.entry (M.map up) 1 i = TRIO.entry M 1 i :=
  congrArg (fun a => a.2.1) (up_col h)

theorem next0 (M : Mat) : TRIO.nextrel0 (M.map up) = TRIO.nextrel0 M := by
  funext a b; apply propext
  unfold TRIO.nextrel0
  simp only [List.length_map]
  by_cases ha : a < M.length
  · by_cases hb : b < M.length
    · rw [e0 ha, e0 hb, Nat.add_lt_add_iff_right]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => forall_congr' fun c => imp_congr_right fun hc => ?_
      rw [e0 (show c < M.length by omega), Nat.add_le_add_iff_right]
    · simp [hb]
  · simp [ha]

theorem le0 (M : Mat) : TRIO.le0 (M.map up) = TRIO.le0 M := by
  funext a b; simp only [TRIO.le0, next0, List.length_map]

theorem next1 (M : Mat) : TRIO.nextrel1 (M.map up) = TRIO.nextrel1 M := by
  funext a b; apply propext
  unfold TRIO.nextrel1
  simp only [List.length_map, le0]
  by_cases ha : a < M.length
  · by_cases hb : b < M.length
    · rw [e1 ha, e1 hb]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun c =>
          imp_congr_right fun hc => ?_
      rw [e1 hc.2.1]
    · simp [hb]
  · simp [ha]

theorem len (M : Mat) : (pack M).length = 2 + M.length := by
  rw [pack, List.length_append, List.length_map]; rfl

theorem pcol (hi : i < M.length) : col (pack M) (2+i) = up (col M i) :=
  (Blocks.col_right highM.1 (M.map up) i).trans (up_col hi)

theorem p0 (hi : i < M.length) : entry (pack M) 0 (2+i) = entry M 0 i + 1 :=
  congrArg Prod.fst (pcol hi)
theorem p1 (hi : i < M.length) : entry (pack M) 1 (2+i) = entry M 1 i :=
  congrArg (fun a => a.2.1) (pcol hi)
theorem p2 (hi : i < M.length) : entry (pack M) 2 (2+i) = entry M 2 i :=
  congrArg (fun a => a.2.2) (pcol hi)

theorem par0 (hi : i < M.length) :
    par (pack M) 0 (2+i) = some (2+j) ↔ par M 0 i = some j := by
  rw [par0_iff _ (by rw [len]; omega), par0_iff _ hi]
  exact (TRIO.nextrel0_append_right highM.1 (M.map up) j i).trans (by rw [next0])

theorem par1 (hi : i < M.length) :
    par (pack M) 1 (2+i) = some (2+j) ↔ par M 1 i = some j := by
  rw [par1_iff _ (by rw [len]; omega), par1_iff _ hi]
  exact (TRIO.nextrel1_append_right highM.1 (M.map up) j i).trans (by rw [next1])

theorem kids (M : Mat) (i : Nat) :
    children (pack M) (2+i) = (children M i).map (fun j => 2+j) := by
  rw [pack, ← show highM.1.length = 2 by rfl, Blocks.kids]
  congr 1
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (children_sorted _ _)
  intro j
  rw [mem_children_iff, mem_children_iff, List.length_map]
  exact and_congr_right fun hj => by
    rw [par0_iff _ (by simpa), par0_iff _ hj, next0]

theorem root_par (hm : Inv2 M) (hi : i < M.length) :
    par (pack M) 0 (2+i) = some 0 ↔ col M i = (0,0,0) := by
  rw [par0_spec, p0 hi]
  constructor
  · rintro ⟨_, _, hc⟩
    have h : entry M 0 i + 1 ≤ 1 := hc 1 (by decide) (by omega)
    have he : entry M 0 i = 0 := by omega
    obtain ⟨h1,h2⟩ := hm.z0 _ hi he
    exact Prod.ext he (Prod.ext h1 h2)
  · intro hc
    rw [e0_of_col hc]
    refine ⟨by omega, by exact Nat.zero_lt_one, ?_⟩
    intro j hj hj'
    by_cases h : j = 1
    · subst j; exact le_refl 1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [p0 (by omega)]; omega

theorem first_leaf (hm : Inv2 M) : children (pack M) 1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  have := par_lt _ _ _ _ hp
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  rw [len] at hl
  have hi : i < M.length := by omega
  cases he : par M 0 i with
  | none =>
    rw [(root_par hm hi).mpr (col_zero_of_top hm.z0 hm.e00 hi he)] at hp; contradiction
  | some k => rw [(par0 hi).mpr he] at hp; have := Option.some.inj hp; omega

theorem root_kids (hm : Inv2 M) :
    children (pack M) 0 = 1 :: (roots M).map (fun i => 2+i) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_cons]
    refine ⟨?_, List.Pairwise.map _ (fun a b h => by omega) (roots_sorted _)⟩
    intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; omega
  intro i
  rw [mem_children_iff, len, List.mem_cons, List.mem_map]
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

theorem W_ge (hm : Std2 M) : head (ev2r M) ≤ W :=
  le_trans (head_le_self _) (le_trans (Blocks.suffix_lt hm).le (by decide))

theorem arg_ot (hm : Std2 M) : isOT (app W (ev2r M)) = true := by
  apply isOT_app_of (by decide) (ev2r_ot (std2_inv2 hm))
  intro q hq
  rw [show q = W from List.mem_singleton.mp hq]
  exact W_ge hm

theorem wrap_ot (hm : Std2 M) : isOT (wrap (ev2r M)) = true := by
  by_cases hz : ev2r M = z
  · rw [hz]; decide
  refine isOT_psi_iff.mpr ⟨rfl, arg_ot hm, rfl, z_le _, ?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h | h
  · exact lt_of_lt_of_le (comps_lt (a := z) (b := W) (c := z) (by decide) g h) (le_app_self _ _)
  · have hh : head (ev2r M) ≤ psi z W z :=
      le_trans (head_le_self _) (Blocks.suffix_lt hm).le
    have he := comps_tail_le (ev2r_ot (std2_inv2 hm)) hh g h
    exact lt_of_le_of_lt he ((app_lt_app_left_iff W).mpr (show z < ev2r M from
      lt_of_le_of_ne (z_le _) (Ne.symm hz)))

theorem root_sum (hm : Std2 M) :
    sumN (W :: (roots M).map (o2r M)) = app W (ev2r M) := by
  have h := std2_inv2 hm
  have hs : ∀ t ∈ (roots M).map (o2r M), Single t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    exact single_o2r h.g2 i
  have he : summands (ev2r M) = (roots M).map (o2r M) :=
    (sumN_dec _ hs h.rd).2
  have hw : Single W := ⟨by decide, _, _, rfl⟩
  have hd : (W :: (roots M).map (o2r M)).Pairwise (fun a b => b ≤ a) := by
    rw [List.pairwise_cons]
    refine ⟨?_, h.rd⟩
    intro q hq
    rw [← he] at hq
    exact le_trans (summands_le_head (ev2r_ot h) _ hq) (W_ge hm)
  apply eq_of_summands
  rw [(sumN_dec _ (by simpa using And.intro hw hs) hd).2, summands_app, he]
  rfl

theorem p_roots (M : Mat) : roots (pack M) = [0] := by
  apply eq_of_sorted_mem _ _ (roots_sorted _) (by simp)
  intro i
  rw [mem_roots, len, List.mem_singleton]
  constructor
  · rintro ⟨hi, hc⟩
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with he | he | he
    · exact he
    · subst i; exact absurd hc (by intro e; cases e)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    have ho := e0_of_col hc
    rw [p0 (by omega)] at ho; omega
  · rintro rfl; exact ⟨by omega, rfl⟩

def ix (P : Mat) (i : Nat) := P.length + (2+i)

theorem ppar1 (P : Mat) (hi : i < M.length) (hp : par M 1 i = some j) :
    par (P ++ pack M) 1 (ix P i) = some (ix P j) := by
  unfold ix
  rw [par1_iff _ (by rw [List.length_append,len]; omega), TRIO.nextrel1_append_right,
    ← par1_iff _ (by rw [len]; omega)]
  exact (par1 hi).mpr hp

theorem clean {N : Mat} {ρ : Valn} (he : entry N 2 j = 0) : cnt N ρ i j = ρ.o j := by
  have hu : isUpg N j = false := by
    simp only [isUpg, List.any_eq_false]
    intro k _
    simp [show upg N k ≠ some j from fun e => upg_ne_e2z e he]
  have hb : col N j ≠ bump N i := by
    intro e
    have hh : entry N 2 j = 1 := congrArg (fun a => a.2.2) e
    omega
  simp [cnt, hu, hb]

theorem inner {P : Mat} {ρ : Valn} (hm : Std2 M) (hc : Cons (P ++ pack M) ρ) :
    ∀ i, i < M.length → ρ.o (ix P i) = o2r M i := by
  let σ : Valn := ⟨fun i => ρ.o (ix P i), fun i => ρ.v (ix P i)⟩
  have h := std2_inv2 hm
  have row (j : Nat) (hj : j < M.length) : entry (P ++ pack M) 2 (ix P j) = 0 := by
    rw [ix, Blocks.ent_right, p2 hj, h.row2]
  have hn (i : Nat) : upg M i = none := by
    cases e : upg M i with
    | none => rfl
    | some k => exact (upg_ne_e2z e (h.row2 k)).elim
  have hs : Cons M σ := by
    intro i hi
    obtain ⟨ho,hv⟩ := hc (ix P i) (by rw [ix,List.length_append,len]; omega)
    constructor
    · have he : children (P ++ pack M) (ix P i) = (children M i).map (ix P) := by
        rw [ix, Blocks.kids, kids, List.map_map]; rfl
      rw [oRhs, he, List.map_map] at ho
      have he' : (children M i).map (cnt (P ++ pack M) ρ (ix P i) ∘ ix P) =
          (children M i).map (cnt M σ i) := by
        apply List.map_congr_left
        intro j hj
        rw [Function.comp_apply, clean (row j (mem_children hj).2), clean (h.row2 j)]
      rw [he'] at ho; exact ho
    · have hh : entry (P ++ pack M) 1 (ix P i) = entry M 1 i := by
        rw [ix, Blocks.ent_right, p1 hi]
      rw [vRhs, hh, row i hi, if_pos rfl] at hv
      rw [vRhs, h.row2, if_pos rfl, hn]
      by_cases hz : entry M 1 i = 0
      · rw [if_pos hz] at hv ⊢; exact hv
      obtain ⟨p,hp,_⟩ := h.g2.f1 i (by omega)
      have hp' := ppar1 P hi hp
      have hu : upg (P ++ pack M) (ix P i) = none := by
        cases e : upg (P ++ pack M) (ix P i) with
        | none => rfl
        | some k =>
          obtain ⟨m,h1,h2,_⟩ := upg_spec e
          rw [hp'] at h1; cases h1
          have he := par_lt _ _ _ _ h2
          have hb := upg_lt (by rw [ix,List.length_append,len]; omega) e
          rw [List.length_append,len] at hb
          unfold ix at he
          obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show P.length+2 ≤ k by omega)
          exact (upg_ne_e2z e (by rw [hj, Nat.add_assoc]; exact row j (by omega))).elim
      rw [hu, hp'] at hv
      rw [hp]; exact hv
  obtain ⟨r,hr⟩ := rk_std (Interval.standard hm).1 (Interval.standard hm).2
  exact fun i hi => (cons_unique hs (Interval.cons2 h) hr i hi).1

theorem atom (hm : Std2 M) : Roots (pack M) (wrap (ev2r M)) := by
  apply Roots.atom ⟨wrap_ot hm, _, _, rfl⟩
  intro P ρ r hc _
  rw [p_roots, List.map_singleton, Nat.add_zero]
  congr 1
  let L := P.length
  let A := P ++ pack M
  have h := std2_inv2 hm
  have hl : A.length = L + (2 + M.length) := by
    rw [show A = _ from rfl, List.length_append, len]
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
    rw [Blocks.ent_right, p1 hi'] at ha
    obtain ⟨p,hp,_⟩ := h.g2.f1 i (by omega)
    have heq := (ppar1 P hi' hp).symm.trans hm
    have := Option.some.inj heq
    unfold ix at this; unfold L at this; omega
  have hv : ρ.v L = z := by
    have := (hc L (by change L < A.length; omega)).2
    rw [vRhs, if_pos (e1_of_col e0)] at this
    exact this
  have hleaf : children A (L+1) = [] := by
    unfold A L; rw [Blocks.kids, first_leaf h]; rfl
  have hfirst : cnt A ρ L (L+1) = W := by
    obtain ⟨ho,hv'⟩ := hc (L+1) (by change L+1 < A.length; omega)
    change ρ.v _ = vRhs A _ _ at hv'
    change ρ.o _ = oRhs A _ _ at ho
    rw [vRhs, e1_of_col e1, e2_of_col e1, if_neg (by decide), if_neg (by decide),
      h1, vOpt, hv, hleaf] at hv'
    rw [oRhs, hv', hleaf] at ho
    rw [cnt, e1, hu, bump, e0_of_col e0, e1_of_col e0, if_neg (by decide), if_neg (by simp), ho]
    simp only [List.map_nil]; decide +kernel
  have hh : (children A L).map (cnt A ρ L) = W :: (roots M).map (o2r M) := by
    have e : children A L = (children (pack M) 0).map (fun i => L+i) := Blocks.kids P (pack M) 0
    rw [e, root_kids h, List.map_cons, List.map_cons, hfirst, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' := (mem_roots.mp hi).1
    change cnt (P ++ pack M) ρ L (ix P i) = _
    rw [clean (by rw [ix, Blocks.ent_right, p2 hi', h.row2])]
    exact inner hm hc i hi'
  have ho : ρ.o L = oRhs A ρ L := (hc _ (by change L < A.length; omega)).1
  rw [ho, oRhs, hv, hh, root_sum hm]
  exact sf_ot (wrap_ot hm)

theorem take (M : Mat) (r : Nat) : (pack M).take (2+r) = pack (M.take r) := by
  unfold pack
  rw [List.take_append, List.take_of_length_le (by change 2 ≤ 2+r; omega),
    show highM.1.length = 2 by rfl, Nat.add_sub_cancel_left, List.map_take]

theorem gexp {r l : Nat} (h : r+l ≤ M.length) (d n : Nat) :
    TRIO.gexp (pack M) (2+r) l d 0 n = pack (TRIO.gexp M r l d 0 n) := by
  have he (k : Nat) : TRIO.gcopy (pack M) (2+r) l d 0 k =
      (TRIO.gcopy M r l d 0 k).map up := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hl : j < l := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.mul_zero, ite_self,
      Nat.add_zero, ← entry_eq, Nat.add_assoc]
    have h' : r+j < M.length := by omega
    rw [p0 h', p1 h', p2 h']
    unfold up
    simp; omega
  rw [TRIO.gexp, take, TRIO.gexp]
  simp only [TRIO.gcopies, he]
  simp only [pack, List.map_append, List.map_flatMap, List.append_assoc]

def lastIdx (M : Mat) := M.length - 1

theorem expansion_data (hm : Std2 M) (hne : M ≠ []) (hcol : col M (lastIdx M) ≠ (0,0,0)) :
    ∃ r d, r < lastIdx M ∧ (∀ n, expand M n = TRIO.gexp M r (lastIdx M-r) d 0 n) ∧
      ∀ n, expand (pack M) n = pack (expand M n) := by
  unfold lastIdx at *

  have hI := std2_inv2 hm
  have hpos := List.length_pos_iff.mpr hne
  have hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := by
    rintro ⟨e0, e1, e2⟩
    apply hcol
    exact Prod.ext e0 (Prod.ext e1 e2)
  have hx0 : 0 < entry M 0 (M.length - 1) := by
    rcases Nat.eq_zero_or_pos (entry M 0 (M.length - 1)) with he | he
    · obtain ⟨e1, e2⟩ := hI.z0 (M.length - 1) (by omega) he
      exact (hz ⟨he, e1, e2⟩).elim
    · exact he
  have hM : 2 ≤ M.length := by
    by_contra he
    rw [show M.length - 1 = 0 by omega, hI.e00] at hx0; omega
  have ht : TRIO.srow M (M.length - 1) = if 0 < entry M 1 (M.length - 1) then 1 else 0 := by
    unfold TRIO.srow; rw [← entry_eq, ← entry_eq, hI.row2]; simp
  have hi : M.length-1 < M.length := by omega
  have hl : (pack M).length-1 = 2+(M.length-1) := by rw [len]; omega
  have ht' : TRIO.srow (pack M) ((pack M).length-1) = TRIO.srow M (M.length-1) := by
    unfold TRIO.srow
    simp only [hl, ← entry_eq, p1 hi, p2 hi]; rfl
  have hp : ∃ r, par M (TRIO.srow M (M.length-1)) (M.length-1) = some r ∧
      par (pack M) (TRIO.srow (pack M) ((pack M).length-1)) ((pack M).length-1) = some (2+r) := by
    rw [ht', hl, ht]
    split
    · rename_i hb
      obtain ⟨r, hr, _⟩ := hI.g2.f1 _ hb
      exact ⟨r, hr, (par1 hi).mpr hr⟩
    · obtain ⟨r, hr⟩ := par0_some_of (M := M) (show 0 < M.length-1 by omega)
        (by rw [hI.e00]; exact hx0)
      exact ⟨r, hr, (par0 hi).mpr hr⟩
  obtain ⟨r, hr, hp⟩ := hp
  have hrl := par_lt _ _ _ _ hr
  have hr' : r < M.length := by omega
  have ht0 : ¬ 1 < TRIO.srow M (M.length-1) := by rw [ht]; split <;> omega
  let d := if 0 < TRIO.srow M (M.length-1) then
    TRIO.entry M 0 (M.length-1) - TRIO.entry M 0 r else 0
  have he (n : Nat) : expand M n = TRIO.gexp M r (M.length-1-r) d 0 n := by
    rw [expand_eq_gexp _ n hM hz hr, if_neg ht0]
  refine ⟨r,d,hrl,he,?_⟩
  intro n
  rw [expand_eq_gexp _ n (by rw [len]; omega) (fun hh => by
    have := hh.1; rw [hl, ← entry_eq, p0 hi] at this; omega) hp, ht', if_neg ht0,
    hl, Nat.add_sub_add_left, ← entry_eq, ← entry_eq, p0 hi, p0 hr',
    Nat.add_sub_add_right, he]
  exact gexp (by omega) d n

theorem zero_step (hm : Std2 M) (hne : M ≠ []) (hz : col M (lastIdx M) = (0,0,0)) (n : Nat) :
    expand (pack M) n = (List.range n).flatMap (fun _ => pack (expand M 0)) := by
  have hh := List.length_pos_iff.mpr hne
  have hl : (pack M).length-1 = 2+lastIdx M := by rw [len, lastIdx]; omega
  have hc : col (pack M) ((pack M).length-1) = (1,0,0) := by
    rw [hl, pcol (by unfold lastIdx; omega), hz]; rfl
  have ht : TRIO.srow (pack M) ((pack M).length-1) = 0 := by
    unfold TRIO.srow; rw [← entry_eq, ← entry_eq, e2_of_col hc, e1_of_col hc]; rfl
  rw [expand_eq_gexp_t0 _ n (by rw [len]; omega) (fun h => by
    have he := h.1; rw [← entry_eq, e0_of_col hc] at he; contradiction)
    (r := 0) (by rw [ht, hl]; exact (root_par (std2_inv2 hm) (by unfold lastIdx; omega)).mpr hz) ht]
  have he (k : Nat) : TRIO.gcopy (pack M) 0 ((pack M).length-1-0) 0 0 k = pack (expand M 0) := by
    rw [expand_zero_last hne hz, ← take, ← show (pack M).length-1 = 2+(M.length-1) from hl]
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hk : j < (pack M).length := by simp at hj'; omega
    unfold TRIO.gcopy
    simp only [List.getElem_take, List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
      Nat.mul_zero, ite_self, Nat.add_zero, ← entry_eq, ← col_eq_entries]
    simp [col, List.getD_eq_getElem?_getD, hk]
  simp only [TRIO.gexp, TRIO.gcopies, List.take_zero, List.nil_append, he]

theorem limit_cof (hm : Std2 M) (hn : M ≠ []) (hz : col M (lastIdx M) ≠ (0,0,0)) :
    ev2r M ≠ z ∧ cof (ev2r M) = .omega := by
  have hpos := List.length_pos_iff.mpr hn
  have hd (n : Nat) := (twoRow_desc_inv hpos (std2_inv2 hm) n).2
  have hne : ev2r M ≠ z := (lt_of_le_of_lt (z_le _) (hd 0)).ne'
  refine ⟨hne, ?_⟩
  rcases cof_of_lt_Om1 _ (ev2r_ot (std2_inv2 hm)) (val_lt_Om1 (Interval.val2 hm)) hne with h|h
  · obtain ⟨n, hh⟩ := Interval.approx hm hn hz 0
    have he := le_trans (le_fs_of_cof_succ h (hd (n+1)) _) hh
    let A : trio.State := ⟨M, Interval.standard hm⟩
    have hr := expansion_reach A (Nat.le_succ n)
    rcases reflTransGen_iff_eq_or_transGen.mp hr with eq | hr
    · have ee : (expand M (n+1)).length = (expand M n).length :=
        congrArg (fun X : trio.State => X.1.length) eq
      obtain ⟨r,d,hl,he,_⟩ := expansion_data hm hn hz
      unfold lastIdx at *
      rw [he, he, TRIO.gexp_length (by omega), TRIO.gexp_length (by omega), Nat.succ_mul] at ee
      omega
    · exact absurd (Interval.smaller (.inr (.exp _ hm)) hr (Interval.val2 (.exp _ hm))
        (Interval.val2 (.exp _ hm))) he.not_gt
  · exact h

theorem wrap_lt {a b : T} (h : a < b) : wrap a < wrap b :=
  T.psi_lt_psi.mpr (.inr (.inl ⟨rfl, (app_lt_app_left_iff _).mpr h⟩))

theorem wrap_le {a b : T} (h : a ≤ b) : wrap a ≤ wrap b :=
  h.elim (fun e => (wrap_lt e).le) (fun e => le_of_eq (congrArg wrap e))

theorem wrapped_cof {x y : T} (hx : isOT x = true) (hn : x ≠ z) (hc : cof x = .omega)
    (hw : isOT (wrap x) = true) (hy : isOT y = true) (hl : y < wrap x) :
    ∃ t, isOT t = true ∧ t < x ∧ y ≤ wrap t := by
  have hs : isSucc (app W x) = false := by
    rw [isSucc_app _ hn]
    exact Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [hc] at this; contradiction)
  have ha : app W x ≠ z := fun h => hn (app_eq_z h).2
  have ho : cof (wrap x) = .omega := by
    rw [wrap, cof, if_neg ha, if_neg (by rw [hs]; simp), cof_app _ hn, hc]
  obtain ⟨k,hk⟩ := fs_cof_omega _ hw ho y hy hl
  have ht := fs_ot_lt hx ⟨isOT_natT k, by rw [hc]; exact ⟨k,rfl⟩⟩
  refine ⟨_,ht.1,ht.2,?_⟩
  rw [wrap, fs, if_neg ha, if_neg (by rw [hs]; simp), cof_app _ hn, hc] at hk
  simp only [fs_app _ hn] at hk
  exact hk.le

/-- Adding one zero column to the argument produces all finite multiples. -/
theorem copies_tree {N : Mat} {x : T} (ht : Tree N x) (hs : Single x)
    (hm : Std M) (he : ∀ n, expand M n = (List.range n).flatMap (fun _ => N)) (n : Nat) :
    Tree (expand M n) (mulT x n) := by
  induction n with
  | zero =>
    rw [he]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have eq : expand M (n+1) = N ++ expand M n := by
      rw [he, he, Nat.add_comm n 1, List.range_add, List.flatMap_append, List.flatMap_map]
      simp
    have h1 := Std.exp (n+1) hm
    have h2 := expand_ne_SRO hm (n+1)
    rw [eq] at h1 h2 ⊢
    refine ht.join hs ih ?_ h1 h2
    cases n
    · exact z_le _
    · obtain ⟨_,a,b,rfl⟩ := hs
      exact le_refl _

theorem tree_aux (hm : Std2 M) (hp : Std (pack M)) (hs : pack M ≠ SRO) :
    Tree (pack M) (wrap (ev2r M)) := by
  suffices ∀ A : trio.State, Std2 A.1 → Std (pack A.1) → pack A.1 ≠ SRO →
      Tree (pack A.1) (wrap (ev2r A.1)) from this ⟨M, Interval.standard hm⟩ hm hp hs
  intro A
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    intro hm hp hs
    by_cases hn : A.1 = []
    · rw [hn]; exact line_tree 0
    have recstep (n : Nat) := ih (trio.step A n) ⟨hn,n,rfl⟩ (.exp n hm)
    by_cases hz : col A.1 (lastIdx A.1) = (0,0,0)
    · have he := zero_step hm hn hz
      have he1 : expand (pack A.1) 1 = pack (expand A.1 0) := by rw [he]; simp
      have h1 := Std.exp 1 hp
      have h2 := expand_ne_SRO hp 1
      rw [he1] at h1 h2
      have ht : Tree (pack (expand A.1 0)) (wrap (ev2r (expand A.1 0))) := recstep 0 h1 h2
      have hx : Single (wrap (ev2r (expand A.1 0))) := ⟨wrap_ot (.exp _ hm), _, _, rfl⟩
      have es : ev2r A.1 = app (ev2r (expand A.1 0)) one := by
        have hc := Interval.val2 (.exp 0 hm)
        have ho := ev2r_ot (std2_inv2 (.exp 0 hm))
        rw [expand_zero_last hn hz] at hc ho ⊢
        exact val_zero_last hn hz (Interval.val2 hm) hc ho
      have hc : cof (wrap (ev2r A.1)) = .omega := by
        rw [es, wrap, ← app_assoc, cof_succ_arg]
      have hf (n : Nat) : fs (wrap (ev2r A.1)) (natT n) =
          mulT (wrap (ev2r (expand A.1 0))) n := by
        rw [es, wrap, ← app_assoc, fs_succ_arg]; rfl
      refine .node _ hp hs (atom hm) (fun n _ => copies_tree ht hx hp he n) ?_ ?_
      · intro n _
        rw [← hf]
        exact (fs_ot_lt (wrap_ot hm) ⟨isOT_natT n, by rw [hc]; exact ⟨_,rfl⟩⟩).2
      · intro y hy hl
        obtain ⟨k,hk⟩ := fs_cof_omega _ (wrap_ot hm) hc y hy hl
        rw [hf] at hk
        exact ⟨k,hk.le⟩
    · obtain ⟨_,_,_,_,he⟩ := expansion_data hm hn hz
      refine .node (fun n => wrap (ev2r (expand A.1 n))) hp hs (atom hm) ?_ ?_ ?_
      · intro n _
        have h1 := Std.exp n hp
        have h2 := expand_ne_SRO hp n
        rw [he] at h1 h2 ⊢
        exact recstep n h1 h2
      · exact fun n _ => wrap_lt
          (twoRow_desc_inv (List.length_pos_iff.mpr hn) (std2_inv2 hm) n).2
      · intro y hy hl
        obtain ⟨hne,ho⟩ := limit_cof hm hn hz
        obtain ⟨t,hot,hlt,hle⟩ := wrapped_cof (ev2r_ot (std2_inv2 hm)) hne ho (wrap_ot hm) hy hl
        obtain ⟨n,_,hv,hv'⟩ := Interval.eval_cof (A := A) (.inr hm) (Interval.val2 hm) hot hlt
        rw [val_unique hv (Interval.val2 (.exp _ hm))] at hv'
        exact ⟨n, le_trans hle (wrap_le hv')⟩

theorem cap_std : Std cap := by
  have h0 := std_take (Std.exp 1 Std.sro) 3 (by decide)
  have h1 := std_take (Std.exp 2 h0) 3 (by decide)
  have h2 := std_take (Std.exp 2 h1) 3 (by decide)
  have h3 := std_take (Std.exp 2 h2) 3 (by decide)
  have h4 := std_take (Std.exp 2 h3) 3 (by decide)
  exact Std.exp 2 h4

theorem cap_eval : evaluate cap = bound := by decide

theorem cap_step (n : Nat) : expand cap n = pack (expand highM.1 n) := by
  change highM.1 ++ (List.range n).flatMap (fun a => [(1+a*1,0+a*1,0)]) =
    highM.1 ++ ((List.range n).flatMap (fun a => [(0+a*1,0+a*1,0)])).map up
  simp [List.map_flatMap, up, Nat.add_comm]

theorem child (n : Nat) :
    Tree (expand cap n) (wrap (ev2r (expand highM.1 n))) := by
  have h1 := Std.exp n cap_std
  have h2 := expand_ne_SRO cap_std n
  rw [cap_step] at h1 h2 ⊢
  exact tree_aux (Interval.high_step n) h1 h2

def top : trio.State := ⟨cap, cap_std, by decide⟩

def segment : Cut where
  last := top
  good B hr := by
    rcases hr.cases_tail with e | ⟨_,h,_,n,rfl⟩
    · subst B
      refine ⟨?_, ?_⟩
      · change isOT (evaluate cap) = true
        rw [cap_eval]; decide
      rintro _ ⟨_, n, rfl⟩
      change evaluate (expand cap n) < evaluate cap
      rw [cap_eval, (child n).eval]
      exact wrap_lt (Interval.high_lt n)
    · exact (child n).cut.good B h
  covers B hr y hy hl := by
    rcases hr.cases_tail with e | ⟨_,h,_,n,rfl⟩
    · subst B
      change y < evaluate cap at hl
      rw [cap_eval] at hl
      obtain ⟨t,hot,hlt,hle⟩ := wrapped_cof (x := Multiples.x) (by decide)
        (by decide) (by decide) (by decide) hy hl
      obtain ⟨n,hn⟩ := Interval.high_cof hot hlt
      refine ⟨n, ?_⟩
      change y ≤ evaluate (expand cap n)
      rw [(child n).eval]
      exact le_trans hle (wrap_le hn)
    · exact (child n).cut.covers B h y hy hl

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ bound := by
  change readTerm a.1 ≤ evaluate cap ↔ _
  rw [cap_eval]

theorem includes_stack {A : trio.State} (h : Stack.segment.Inside A) : segment.Inside A := by
  have hl : TRIO.seqlex summit cap := by
    simp [summit, cap, TRIO.seqlex, TRIO.collt]
  exact ReflTransGen.trans h
    (Interval.reach_lex top Stack.top (by change summit ≠ []; decide) hl).to_reflTransGen

theorem includes {A : trio.State} (ha : Interval.Inside A) : segment.Inside A :=
  includes_stack (Stack.includes ha)

theorem extends_stack {x : Term} (h : Stack.segment.run? x = some M) :
    segment.run? x = some M := by
  obtain ⟨⟨A, e, ha⟩, hv⟩ := Stack.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A, e, includes_stack ha⟩, hv⟩

theorem pack_inside (hm : Std2 M) : ∃ A : trio.State, A.1 = pack M ∧ segment.Inside A := by
  induction hm with
  | diag k =>
    refine ⟨trio.step top (k+1), ?_, segment.down .refl ⟨by change cap ≠ []; decide, k+1, rfl⟩⟩
    change expand cap (k+1) = _
    rw [cap_step, Interval.diag_step]
  | @exp N n hm ih =>
    obtain ⟨A,ha,hr⟩ := ih
    by_cases he : N = []
    · rw [he, expand_nil']
      exact ⟨A, ha.trans (by rw [he]), hr⟩
    have hn : A.1 ≠ [] := by rw [ha]; intro h; cases h
    suffices ∃ k, expand (pack N) k = pack (expand N n) by
      obtain ⟨k,hk⟩ := this
      refine ⟨trio.step A k, ?_, segment.down hr ⟨hn,k,rfl⟩⟩
      change expand A.1 k = _
      rw [ha,hk]
    by_cases hz : col N (lastIdx N) = (0,0,0)
    · refine ⟨1, ?_⟩
      rw [zero_step hm he hz, expand_zero_last he hz, expand_zero_last he hz]; simp
    obtain ⟨_,_,_,_,eq⟩ := expansion_data hm he hz
    exact ⟨n,eq n⟩

theorem pack_val (hm : Std2 M) : Val (pack M) (wrap (ev2r M)) := by
  obtain ⟨A,ha,_⟩ := pack_inside hm
  have hs : Std (pack M) := ha ▸ A.2.1
  have hn : pack M ≠ SRO := ha ▸ A.2.2
  rw [← (tree_aux hm hs hn).eval]
  exact evaluate_val hs hn

/-- Convert psi_0(W_w + t) by reusing the already computed matrix for t. -/
theorem run_wrap {x : Term} (h : Interval.run? x = some M) :
    segment.run? (.psi .nil (.cons Term.tw .nil x)) = some (pack M) := by
  obtain ⟨ha, hv⟩ := Interval.run_iff.mp h
  apply segment.run_iff.mpr
  change _ ∧ Val (pack M) (wrap (readTerm x))
  rcases ha with rfl | hm
  · refine ⟨⟨top,rfl,.refl⟩,?_⟩
    rw [val_unique hv high_val]
    change Val cap bound
    rw [← cap_eval]
    exact evaluate_val cap_std (by decide)
  · rw [val_unique hv (Interval.val2 hm)]
    exact ⟨pack_inside hm, pack_val hm⟩


theorem contains_high : segment.Inside highM := includes (.inl rfl)

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(Omega_omega + psi_0(Omega_omega))"
  "拡張ブーフホルツの psi_0(W_w + psi_0(W_w)) 以下"
  "standard BM4 matrices through (000)(111)(100)(211)"
  "(000)(111)(100)(211) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {x : Term} : segment.run? x = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex cap M ∧ Val M (readTerm x) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem raw_image (M : Mat) : (∃ a, segment.toAll a = asBms M) ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex cap M :=
  segment.raw_image contains_high M

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ bound ∨ ¬ TRIO.seqlex cap A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

theorem rank_wrap {x : Term} (h : Interval.run? x = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms (pack M)) =
      Term.val (.psi .nil (.cons Term.tw .nil x)) :=
  segment.rank_of_run (run_wrap h)

theorem rank_inverse_iff_above :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#guard segment.run? (.psi .nil (.cons Term.tw .nil high.1)) == some cap
#guard segment.run? (.psi .nil (.cons Term.tw .nil Term.tw)) == some summit
#guard segment.run? (.psi .nil (.cons Term.tw .nil (.psi .nil Term.tW))) ==
  some [(0,0,0),(1,1,1),(1,0,0),(2,1,0)]
#guard segment.run? (.cons .nil (.cons Term.tw .nil (.psi .nil Term.tW)) Term.t1) ==
  some [(0,0,0),(1,1,1),(1,0,0),(2,1,0),(0,0,0)]
#guard segment.run? (.cons .nil (.cons Term.tw .nil high.1) Term.t1) == none

#print axioms goals
#print axioms goalsAll
#print axioms extends_stack
#print axioms run_wrap
#print axioms run_iff
#print axioms raw_image
#print axioms rank_val
#print axioms Cut.rank_injective
#print axioms run_iff_rank
#print axioms rank_wrap
#print axioms rank_inverse_iff_above

end Ytosk.Inverse.Lift
