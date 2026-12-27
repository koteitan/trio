import Inverse.Forest

/-! # The final column (100) on a single-root matrix

Only the argument of column zero changes. The extra summand is one,
so every copy count agrees exactly with the Ytosk fundamental sequence.
-/
namespace Ytosk.Inverse.Snoc
open T Relation Witness Forest
open Stack (Roots Tree)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

variable {M : Mat} {x i c : Nat}

/-- The sum supplied to the outermost psi before its final normalization. -/
def arg (M : Mat) := sumN ((children M 0).map (cnt M (valuation M) 0))

section
variable (hx : x + 1 = M.length) (hp : 0 < x) (hl : col M x = (1,0,0))
include hx hp hl

theorem prev : upg M (x-1) = none := by
  unfold upg
  split
  · rfl
  · cases hp : par M 1 (x - 1) with
    | none => rfl
    | some m =>
      simp only
      have h1 : x - 1 + 1 = x := by omega
      rw [h1]
      have hne : col M x ≠ (entry M 0 m + 1, entry M 1 (x - 1), entry M 2 m + 1) := by
        rw [hl]; intro h; simp only [Prod.mk.injEq] at h; omega
      rw [if_neg (fun h => hne h.2)]
      cases hq : par M 0 (x - 1) with
      | none => exact climb_none _ _ _
      | some q =>
        have hqx := par_lt M 0 (x - 1) q hq
        rw [Option.eq_none_iff_forall_ne_some]
        intro a ha
        have := ((climb_chain_iff (par M 0) _ (par_lt M 0) a x q (by omega)).mp ha).2.1
        simp only [decide_eq_true_eq] at this
        obtain ⟨_,he,hh⟩ := this
        rw [e0_of_col hl, e0_of_col he] at hh
        omega

theorem same_upg (hi : i < x) : upg (M.take x) i = upg M i := by
  rcases Nat.lt_or_ge (i+1) x with h|h
  · exact upg_take M h
  rw [show i = x-1 by omega, upg_take_last M (by omega) hp, prev hx hp hl]

variable (ha : Atomic M) (h0 : entry M 0 0 = 0)
include ha h0

theorem parent : par M 0 x = some 0 := by
  rw [par0_spec, e0_of_col hl]
  exact ⟨hp,by omega,fun j hj h => ha.2 j hj (by omega)⟩

theorem other (hi : 0 < i) : x ∉ children M i := by
  intro hh
  have := (mem_children_iff.mp hh).2
  rw [parent hx hp hl ha h0] at this
  simp at this; omega

theorem same_kids (hi : 0 < i) : children (M.take x) i = children M i := by
  rw [children_take,children_filter_x hx (other hx hp hl ha h0 hi)]

theorem same_cnt {ρ : Valn} (hi : i < x) (hc : c ∈ children (M.take x) i) :
    cnt (M.take x) ρ i c = cnt M ρ i c := by
  obtain ⟨hc0,hcl⟩ := mem_children hc
  have hcx : c < x := by simp at hcl; omega
  unfold cnt
  rw [col_take M hcx, bump_take M hi, isUpg_take_eq hx (by rw [prev hx hp hl]; simp) hcx,
    topped_take_eq hx hcx (other hx hp hl ha h0 (by omega))]

theorem same_o {ρ : Valn} (hi : i < x) (hn : 0 < i) :
    oRhs (M.take x) ρ i = oRhs M ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => same_cnt (ρ := ρ) hx hp hl ha h0 hi hc),
    same_kids hx hp hl ha h0 hn]

theorem same_v {ρ : Valn} (h10 : entry M 1 0 = 0) (hi : i < x) :
    vRhs (M.take x) ρ i = vRhs M ρ i := by
  rcases Nat.eq_zero_or_pos i with rfl|hn
  · unfold vRhs
    rw [entry_take M 1 hi, if_pos h10, if_pos h10]
  unfold vRhs
  rw [entry_take M 1 hi, entry_take M 2 hi, par_take M 1 i hi, same_upg hx hp hl hi]
  have he : ∀ j ∈ children (M.take x) i, bumpTerm (M.take x) ρ i j = bumpTerm M ρ i j := by
    intro j hj
    obtain ⟨hjl,hjx⟩ := mem_children hj
    rw [List.length_take] at hjx
    unfold bumpTerm
    rw [col_take M (by omega), bump_take M hi, same_kids hx hp hl ha h0 (by omega : 0 < j)]
  rw [List.map_congr_left he, same_kids hx hp hl ha h0 hn]


theorem same (h10 : entry M 1 0 = 0) {ρ σ : Valn} {r : Bool → Nat → Nat}
    (hc : Cons M ρ) (hd : Cons (M.take x) σ) (hr : Rk (M.take x) r) (hi : i < x) (hn : 0 < i) :
    σ.o i = ρ.o i := by
  have he : (M.take x).length = x := by rw [List.length_take]; omega
  have h := agree_off_at (fun b k => b = true ∧ k = 0) hc hd hr (by omega)
    (fun _ hj hn => same_o hx hp hl ha h0 (by omega) (by simp at hn; omega))
    (fun _ hj _ => same_v hx hp hl ha h0 h10 (by omega))
    (fun _ _ _ => ⟨by simp, fun _ hc _ => by have := (mem_children hc).1; simp; omega⟩)
    (fun _ _ _ _ => ⟨by simp,by simp,fun _ _ _ _ _ hk => by
      have := (mem_children hk).1; simp; omega⟩) i (by omega)
  exact h.1 (by simp; omega)

theorem arg_step (hs : Std M) (hn : M ≠ SRO) (hs' : Std (M.take x)) (hn' : M.take x ≠ SRO) :
    arg M = sf (add (arg (M.take x)) one) := by
  have h10 := e1_of_col (mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs]; simp)).2
  have hc := consistent hs hn
  have hd := consistent hs' hn'
  obtain ⟨_,hr⟩ := rk_std hs' hn'
  have he : (children (M.take x) 0).map (cnt (M.take x) (valuation (M.take x)) 0) =
      (children (M.take x) 0).map (cnt M (valuation M) 0) := by
    apply List.map_congr_left
    intro c h
    obtain ⟨hc0,hcx⟩ := mem_children h
    rw [List.length_take] at hcx
    rw [same_cnt hx hp hl ha h0 hp h]
    unfold cnt
    rw [same hx hp hl ha h0 h10 hc hd hr (by omega) hc0]
  have hx' : x ∈ children M 0 :=
    mem_children_iff.mpr ⟨by omega,parent hx hp hl ha h0⟩
  have hc' : children M 0 = children (M.take x) 0 ++ [x] := by
    rw [children_take]; exact children_split_x hx hx'
  have hx1 : cnt M (valuation M) 0 x = one := by
    have hu : isUpg M x = false := by
      simp only [isUpg,List.any_eq_false]
      intro j _
      simp [show upg M j ≠ some x from fun h => upg_ne_e2z h (e2_of_col hl)]
    have hb : col M x ≠ bump M 0 := by rw [hl]; simp [bump]
    obtain ⟨ho,hv⟩ := hc x (by omega)
    have hv0 : (valuation M).v x = z := by rw [hv,vRhs,if_pos (e1_of_col hl)]
    simp only [cnt,if_neg hb,hu,Bool.false_eq_true,false_and,↓reduceIte]
    rw [ho,oRhs,hv0,children_last_nil hx]
    rfl
  unfold arg
  rw [hc', List.map_append, List.map_singleton, hx1, he]
  simp [sumN,List.foldl_append]

theorem copies : Copies M (M.take x) := by
  have ht : TRIO.srow M x = 0 := by
    unfold TRIO.srow; rw [← entry_eq, ← entry_eq, e2_of_col hl, e1_of_col hl]; rfl
  have hx' : M.length-1 = x := by omega
  rw [← hx'] 
  apply copy_eq (by omega)
  · rw [hx',← entry_eq, e0_of_col hl]; simp
  · rw [hx',ht]; exact parent hx hp hl ha h0
  · rwa [hx']

end

theorem psi_succ {b : T} (ho : isOT (psi z b z) = true) :
    isOT (psi z (app b one) z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,isOT_succ (isOT_arg ho),rfl,z_le _,?_⟩
  intro g hg
  rw [comps_app] at hg
  rcases List.mem_append.mp hg with h|h
  · exact lt_trans ((isOT_psi_iff.mp ho).2.2.2.2 _ h) (lt_succ_self _)
  · have e : g = z := List.mem_singleton.mp h
    rw [e]; exact lt_of_le_of_lt (z_le _) (lt_succ_self _)

theorem root_formula (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) (ho : isOT (arg M) = true) :
    (valuation M).o 0 = psi z (spArg z z (arg M)) z := by
  have h10 := e1_of_col (mem_roots.mp (show 0 ∈ roots M by rw [ha.roots_eq hs]; simp)).2
  obtain ⟨he,hv⟩ := consistent hs hn 0 (List.length_pos_iff.mpr ha.1)
  rw [he, oRhs, hv, vRhs, if_pos h10]
  exact sf_psi_spArg rfl ho

theorem sp_one (b : T) (hb : isOT b = true) : spArg z b one = app b one := by
  have h : ¬ lt b z = true := fun e => (z_le b).not_gt ((lt_iff_lt _ _).mpr e)
  rw [one,spArg_cons,step,if_neg (fun hh => h hh.1)]
  exact add_one_eq_succ hb


theorem raw_root {t : T} (ha : Atomic M) (ht : Tree M t) : (valuation M).o 0 = t := by
  obtain ⟨hs,hn,hr⟩ := ht.data
  obtain ⟨r,h⟩ := rk_std hs hn
  have e := hr.eq [] (valuation M) r (consistent hs hn) h
  obtain ⟨_,_,_,rfl⟩ := ha.single ht
  rw [ha.roots_eq hs,List.map_singleton] at e
  exact (List.cons.inj e).1

theorem extend {b : T} (hx : x+1 = M.length) (hp : 0 < x) (hl : col M x = (1,0,0))
    (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO)
    (ht : Tree (M.take x) (psi z b z)) (ho : isOT (arg (M.take x)) = true) :
    Tree M (psi z (app b one) z) ∧ arg M = app (arg (M.take x)) one := by
  have h0 := ((sInvX_std' hs).resolve_left hn).e00
  have ht' := ht.data
  have ho' := isOT_succ ho
  have hstep := arg_step hx hp hl ha h0 hs hn ht'.1 ht'.2.1
  rw [add_one_eq_succ ho, sf_ot ho'] at hstep
  refine ⟨?_,hstep⟩
  have hat : Atomic (M.take x) := by
    have h := ha.take (by omega)
    rwa [show M.length-1 = x by omega] at h
  have hb := raw_root hat ht
  rw [root_formula hat ht'.1 ht'.2.1 ho] at hb
  have hb' : spArg z z (arg (M.take x)) = b := (T.psi.inj hb).2.1
  have hov : isOT (arg M) = true := hstep.symm ▸ ho'
  have hr : (valuation M).o 0 = psi z (app b one) z := by
    rw [root_formula ha hs hn hov,hstep]
    unfold succ
    rw [spArg_app,hb',sp_one b (isOT_arg ht'.2.2.ot)]
  have hot := psi_succ ht'.2.2.ot
  have hr' : Roots M (psi z (app b one) z) := by
    rw [← hr]
    exact atom (consistent hs hn) ha hs hn (by rw [hr]; exact hot)
  have he := copies hx hp hl ha h0
  have hco := cof_succ_arg z b
  refine .node _ hs hn hr' (fun n _ => Lift.copies_tree ht (hat.single ht) hs he n) ?_ ?_
  · intro n _
    rw [← fs_succ_arg]
    exact (fs_ot_lt hot ⟨isOT_natT n,by rw [hco]; exact ⟨n,rfl⟩⟩).2
  · intro y hy hy'
    obtain ⟨n,h⟩ := fs_cof_omega _ hot hco y hy hy'
    rw [fs_succ_arg] at h
    exact ⟨n,h.le⟩

theorem exact_fs (hx : x+1 = M.length) (hp : 0 < x) (hl : col M x = (1,0,0))
    (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) (ht : Certified (M.take x))
    (ho : isOT (arg (M.take x)) = true) (n : Nat) :
    evaluate (expand M n) = fs (evaluate M) (natT n) := by
  have hat : Atomic (M.take x) := by
    have h := ha.take (by omega)
    rwa [show M.length-1 = x by omega] at h
  have hv := shape (consistent ht.data.1 ht.data.2.1) hat ht.data.1
  obtain ⟨b,hb⟩ := hv
  rw [raw_root hat ht] at hb
  have ht' : Tree (M.take x) (psi z b z) := hb ▸ ht
  have hm := (extend hx hp hl ha hs hn ht' ho).1
  have he := copies hx hp hl ha ((sInvX_std' hs).resolve_left hn).e00
  rw [hm.eval,fs_succ_arg]
  exact (Lift.copies_tree ht' (hat.single ht') hs he n).eval


theorem atomic_snoc {P : Mat} (ha : Atomic P) : Atomic (P ++ [(1,0,0)]) := by
  refine ⟨by simp,?_⟩
  intro i hi h
  rw [List.length_append,List.length_singleton] at h
  by_cases he : i < P.length
  · simpa [entry,List.getD_eq_getElem?_getD,List.getElem?_append_left he] using ha.2 i hi he
  rw [show i = P.length + 0 by omega, Blocks.ent_right]; decide

/-- On atomic matrices the next available column is at least (100). -/
theorem prev_lex (P : Mat) (hp : P ≠ []) (hl : TRIO.seqlex Tower.peak (P ++ [(1,0,0)])) :
    Tower.peak = P ∨ TRIO.seqlex Tower.peak P := by
  cases P with
  | nil => contradiction
  | cons a P =>
    rcases hl with h|⟨h,hl⟩
    · exact .inr (.inl h)
    subst a
    cases P with
    | nil => simp [TRIO.seqlex,TRIO.collt] at hl
    | cons b P =>
      rcases hl with h|⟨h,hl⟩
      · exact .inr (.inr ⟨rfl,.inl h⟩)
      subst b
      cases P with
      | nil => simp [TRIO.seqlex,TRIO.collt] at hl
      | cons c P =>
        rcases hl with h|⟨h,_⟩
        · exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inl h⟩⟩)
        subst c
        cases P with
        | nil => exact .inl rfl
        | cons => exact .inr (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩⟩)


def Core (A : trio.State) := Atomic A.1 ∧ TRIO.seqlex Tower.peak A.1 ∧
    col A.1 (A.1.length-1) ≠ (1,0,0)

def Ready (M : Mat) := Certified M ∧ isOT (arg M) = true

theorem ready_step (hx : x+1 = M.length) (hp : 0 < x) (hl : col M x = (1,0,0))
    (ha : Atomic M) (hs : Std M) (hn : M ≠ SRO) (ht : Ready (M.take x)) :
    Ready M := by
  have hat : Atomic (M.take x) := by
    have h := ha.take (by omega)
    rwa [show M.length-1 = x by omega] at h
  obtain ⟨ht,ho⟩ := ht
  obtain ⟨b,hb⟩ := shape (consistent ht.data.1 ht.data.2.1) hat ht.data.1
  rw [raw_root hat ht] at hb
  have ht' : Tree (M.take x) (psi z b z) := hb ▸ ht
  obtain ⟨hm,he⟩ := extend hx hp hl ha hs hn ht' ho
  exact ⟨by unfold Certified; rw [hm.eval]; exact hm,by rw [he]; exact isOT_succ ho⟩

theorem all_of_core (h : ∀ A : trio.State, Earlier A → Core A →
    isOT (arg A.1) = true ∧ isOT ((valuation A.1).o 0) = true ∧ Remaining.At A.1) :
    ∀ A : trio.State, Certified A.1 ∧
      (Atomic A.1 → TRIO.seqlex Tower.peak A.1 → Ready A.1) := by
  intro A
  induction A using WellFounded.induction bm4_wf.transGen with
  | h A ih =>
    have prevs : Earlier A := fun B hB => (ih B hB).1
    suffices main : Atomic A.1 → TRIO.seqlex Tower.peak A.1 → Ready A.1 from
      ⟨induction_step prevs (fun ha hl => (main ha hl).1),main⟩
    intro ha hl
    by_cases hc : col A.1 (A.1.length-1) = (1,0,0)
    · let x := A.1.length-1
      have hx : x+1 = A.1.length := by
        have := List.length_pos_iff.mpr ha.1; unfold x; omega
      have hp : 0 < x := by
        have hz := ((sInvX_std' A.2.1).resolve_left A.2.2).e00
        have he : entry A.1 0 x = 1 := e0_of_col hc
        by_contra hh
        rw [show x = 0 by omega,hz] at he; contradiction
      have he : A.1.take x ++ [(1,0,0)] = A.1 := by
        have he : A.1[x] = (1,0,0) := by
          simpa [col,← show x = A.1.length-1 from rfl,List.getD_eq_getElem?_getD,
            show x < A.1.length by omega] using hc
        rw [← he,List.take_append_getElem,hx,List.take_length]
      have ht : Atomic (A.1.take x) := ha.take (by omega)
      have hv := copies hx hp hc ha ((sInvX_std' A.2.1).resolve_left A.2.2).e00
      have hv1 : expand A.1 1 = A.1.take x := by rw [hv]; simp
      apply ready_step hx hp hc ha A.2.1 A.2.2
      rcases prev_lex _ ht.1 (by rwa [he]) with hP|hP
      · rw [← hP]
        exact ⟨by unfold Certified; rw [Tower.peak_eval]; exact Forest.peak,by decide⟩
      · rw [← hv1] at ht hP ⊢
        exact (ih (trio.step A 1) (.single ⟨ha.1,1,rfl⟩)).2 ht hP
    obtain ⟨ho,hr,hb⟩ := h A prevs ⟨ha,hl,hc⟩
    exact ⟨certify prevs ha hr hb,ho⟩

theorem complete_of_core (h : ∀ A : trio.State, Earlier A → Core A →
    isOT (arg A.1) = true ∧ isOT ((valuation A.1).o 0) = true ∧ Remaining.At A.1) :
    Complete := complete (fun A => (all_of_core h A).1)

/-! ## Every atomic standard matrix below SRO has a next atomic matrix. -/

def first (n : Nat) : trio.State :=
  ⟨expand SRO n,.exp _ .sro,expand_ne_SRO .sro n⟩

theorem under {M : Mat} (hs : Std M) (hn : M ≠ SRO) :
    ∃ n, ReflTransGen trio.Rel ⟨M,hs,hn⟩ (first n) := by
  induction hs with
  | sro => contradiction
  | @exp M n hs ih =>
    by_cases he : M = SRO
    · subst M; exact ⟨n,.refl⟩
    obtain ⟨m,hm⟩ := ih he
    by_cases hz : M = []
    · subst M; exact ⟨m,hm⟩
    exact ⟨m,hm.head (show trio.Rel (trio.step ⟨M,hs,he⟩ n) ⟨M,hs,he⟩ from ⟨hz,n,rfl⟩)⟩

theorem strict_prefix {A B : trio.State} (he : A.1 ≠ []) (hp : ∃ L, B.1 = A.1 ++ L)
    (hl : A.1.length < B.1.length) : TransGen trio.Rel A B := by
  obtain ⟨L,e⟩ := hp
  apply Interval.reach_lex _ _ he
  rw [e] at hl ⊢
  exact TRIO.seqlex_prefix (by intro h; rw [h,List.append_nil] at hl; omega) _

theorem trans {A B C : trio.State} (h : ReflTransGen trio.Rel A B)
    (g : TransGen trio.Rel B C) : TransGen trio.Rel A C := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with rfl|h
  · exact g
  exact h.trans g

theorem upper (A : trio.State) : ∃ B : trio.State, Atomic B.1 ∧ TransGen trio.Rel A B := by
  obtain ⟨n,hn⟩ := under A.2.1 A.2.2
  refine ⟨first (n+1),base _,trans hn (strict_prefix (base n).1
    (expansion_prefix SRO (Nat.le_succ n)) ?_)⟩
  change (expand SRO n).length < (expand SRO (n+1)).length
  rw [expand_SRO_length,expand_SRO_length]; omega

theorem smaller {A B : trio.State} (hb : Atomic B.1)
    (h : TransGen trio.Rel A B) : TRIO.seqlex A.1 B.1 := by
  rcases TRIO.seqlex_total A.1 B.1 with he|hl|hl
  · have he' : A = B := Subtype.ext he
    subst B; exact (bm4_wf.transGen.irrefl.irrefl _ h).elim
  · exact hl
  · exact (bm4_wf.transGen.irrefl.irrefl _ (h.trans (Interval.reach_lex _ _ hb.1 hl))).elim

theorem no_gap_aux {A P : Mat} (h : ∀ i, i < A.length → 0 < entry A 0 i)
    (hl : TRIO.seqlex A (P ++ [(1,0,0)])) : A = P ∨ TRIO.seqlex A P := by
  induction P generalizing A with
  | nil =>
    cases A with
    | nil => exact .inl rfl
    | cons c A =>
      have hh := h 0 (by simp)
      change 0 < c.1 at hh
      rcases hl with hc|⟨_,ht⟩
      · simp only [TRIO.collt] at hc; omega
      · cases A <;> simp [TRIO.seqlex] at ht
  | cons p P ih =>
    cases A with
    | nil => right; simp [TRIO.seqlex]
    | cons c A =>
      rcases hl with hc|⟨rfl,hc⟩
      · exact .inr (.inl hc)
      rcases ih (A := A) (fun i hi => h (i+1) (by simp [hi])) hc with rfl|hi
      · exact .inl rfl
      · exact .inr (.inr ⟨rfl,hi⟩)

theorem no_gap {A P : Mat} (ha : Atomic A) (hp : P ≠ [])
    (hl : TRIO.seqlex A (P ++ [(1,0,0)])) : A = P ∨ TRIO.seqlex A P := by
  cases P with
  | nil => contradiction
  | cons p P =>
    cases A with
    | nil => exact (ha.1 rfl).elim
    | cons c A =>
      rcases hl with hc|⟨rfl,hc⟩
      · exact .inr (.inl hc)
      rcases no_gap_aux (A := A) (P := P) (fun i hi => ha.2 (i+1) (by omega) (by simp [hi]))
          hc with rfl|hi
      · exact .inl rfl
      · exact .inr (.inr ⟨rfl,hi⟩)


theorem larger_child {B : trio.State} (ha : Atomic B.1) (h : 2 ≤ B.1.length)
    (hc : col B.1 (B.1.length-1) ≠ (1,0,0)) (n : Nat) :
    Atomic (expand B.1 (n+1)) ∧ (expand B.1 n).length < (expand B.1 (n+1)).length := by
  have hi := (sInvX_std' B.2.1).resolve_left B.2.2
  have hx := ha.2 (B.1.length-1) (by omega) (by omega)
  have hz : ¬ (TRIO.entry B.1 0 (B.1.length-1) = 0 ∧ TRIO.entry B.1 1 (B.1.length-1) = 0 ∧
      TRIO.entry B.1 2 (B.1.length-1) = 0) := by rw [← entry_eq]; omega
  obtain ⟨r,hr⟩ := parLast_of hi.e00 hi.r01 hi.r12
    (show col B.1 (B.1.length-1) ≠ (0,0,0) from fun e => hx.ne' (e0_of_col e))
  have hrl := par_lt _ _ _ _ hr
  have hb : r = 0 → 0 < TRIO.srow B.1 (B.1.length-1) := by
    intro he
    subst r
    by_contra hh
    have he := Nat.eq_zero_of_not_pos hh
    rw [he] at hr
    have hp := hi.r0p _ _ hr
    rw [hi.e00] at hp
    apply hc
    rw [col_eq_entries,hp]
    unfold TRIO.srow at he
    rw [← entry_eq, ← entry_eq] at he
    split_ifs at he
    simp only [Prod.mk.injEq,true_and]
    omega
  rw [expand_eq_gexp _ (n+1) h hz hr,expand_eq_gexp _ n h hz hr]
  have hl : r+(B.1.length-1-r)+1 = B.1.length := by omega
  refine ⟨⟨List.length_pos_iff.mp ?_,?_⟩,?_⟩
  · rw [TRIO.gexp_length hl, Nat.succ_mul]; omega
  · intro i hi' hn
    refine positive ha hl ?_ hi' hn
    by_cases he : r = 0
    · right
      rw [if_pos (hb he),he,← entry_eq,← entry_eq,hi.e00]; omega
    exact .inl he
  · rw [TRIO.gexp_length hl,TRIO.gexp_length hl,Nat.succ_mul]; omega

theorem snoc_std (A : trio.State) (ha : Atomic A.1) :
    Std (A.1 ++ [(1,0,0)]) ∧ A.1 ++ [(1,0,0)] ≠ SRO := by
  obtain ⟨B,hb,hr⟩ := upper A
  induction B using WellFounded.induction bm4_wf with
  | h B ih =>
    have hl := smaller hb hr
    have h : 2 ≤ B.1.length := by
      by_contra hh
      have h1 : B.1 = [(0,0,0)] :=
        TRIO.Wset.stts_len_one ((std_stts B.2.1).resolve_left hb.1)
          (by have := List.length_pos_iff.mpr hb.1; omega)
      have he := TRIO.stps_head ((std_stts A.2.1).resolve_left ha.1)
      have hn := ha.1
      rw [h1] at hl
      generalize A.1 = M at he hn hl
      cases M with
      | nil => contradiction
      | cons p M =>
        simp only [List.headD_cons] at he
        subst p
        rcases hl with h|⟨_,h⟩
        · simp [TRIO.collt] at h
        · cases M <;> simp [TRIO.seqlex] at h
    by_cases hc : col B.1 (B.1.length-1) = (1,0,0)
    · let x := B.1.length-1
      have hx : x+1 = B.1.length := by unfold x; omega
      have he : B.1.take x ++ [(1,0,0)] = B.1 := by
        have he : B.1[x] = (1,0,0) := by
          simpa [col,← show x = B.1.length-1 from rfl,List.getD_eq_getElem?_getD,
            show x < B.1.length by omega] using hc
        rw [← he,List.take_append_getElem,hx,List.take_length]
      have ht := hb.take h
      rcases no_gap (P := B.1.take x) ha ht.1 (by rwa [he]) with e|e
      · rw [e,he]; exact B.2
      have hv := copies hx (by omega) hc hb ((sInvX_std' B.2.1).resolve_left B.2.2).e00
      have hv1 : expand B.1 1 = B.1.take x := by rw [hv]; simp
      change Atomic (B.1.take x) at ht
      rw [← hv1] at ht e
      exact ih (trio.step B 1) ⟨hb.1,1,rfl⟩ ht (Interval.reach_lex _ _ ha.1 e)
    rcases hr.to_reflTransGen.cases_tail with he|⟨C,hAC,hCB⟩
    · subst B; exact (bm4_wf.transGen.irrefl.irrefl _ hr).elim
    obtain ⟨_,n,rfl⟩ := hCB
    obtain ⟨ht,hlt⟩ := larger_child hb h hc n
    have hn : (trio.step B n).1 ≠ [] := by
      intro hn
      rcases hAC.cases_tail with e|⟨_,_,hne,_⟩
      · rw [e] at hn; exact ha.1 hn
      · exact hne hn
    exact ih (trio.step B (n+1)) ⟨hb.1,n+1,rfl⟩ ht
      (trans hAC (strict_prefix hn (expansion_prefix B.1 (Nat.le_succ n)) hlt))


def line (P : Mat) (n : Nat) := P ++ List.replicate n (1,0,0)

theorem line_next (P : Mat) (n : Nat) : line P (n+1) = line P n ++ [(1,0,0)] := by
  rw [line, line, List.replicate_succ', List.append_assoc]

theorem line_std (A : trio.State) (ha : Atomic A.1) (n : Nat) :
    Atomic (line A.1 n) ∧ Std (line A.1 n) ∧ line A.1 n ≠ SRO := by
  induction n with
  | zero => simpa [line] using And.intro ha A.2
  | succ n ih =>
    rw [line_next]
    exact ⟨atomic_snoc ih.1, snoc_std ⟨_,ih.2⟩ ih.1⟩

theorem nat_next (n : Nat) : natT (n+1) = app (natT n) one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change psi z z (natT (n+1)) = psi z z (app (natT n) one)
    rw [ih]

theorem line_tree {b : T} (ha : Atomic M) (ht : Tree M (psi z b z))
    (ho : isOT (arg M) = true) (n : Nat) :
    Tree (line M n) (psi z (app b (natT n)) z) ∧ isOT (arg (line M n)) = true := by
  let A : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
  induction n with
  | zero => simpa [line,natT] using And.intro ht ho
  | succ n ih =>
    obtain ⟨ha',hs',hn'⟩ := line_std A ha (n+1)
    change Atomic (line M (n+1)) at ha'
    have hx : (line M n).length+1 = (line M (n+1)).length := by rw [line_next]; simp
    have hp := List.length_pos_iff.mpr (line_std A ha n).1.1
    have hl : col (line M (n+1)) (line M n).length = (1,0,0) := by
      rw [line_next, ← Nat.add_zero (line M n).length,Blocks.col_right]; rfl
    have he : (line M (n+1)).take (line M n).length = line M n := by
      rw [line_next,List.take_left]
    obtain ⟨ht',hc⟩ := extend (b := app b (natT n)) hx hp hl ha' hs' hn'
      (by rw [he]; exact ih.1) (by rw [he]; exact ih.2)
    rw [nat_next, ← app_assoc, hc, he]
    exact ⟨ht',isOT_succ ih.2⟩

end Ytosk.Inverse.Snoc

#print axioms Ytosk.Inverse.Snoc.exact_fs
#print axioms Ytosk.Inverse.Snoc.complete_of_core
#print axioms Ytosk.Inverse.Snoc.snoc_std
#print axioms Ytosk.Inverse.Snoc.line_tree
