import Inverse.Criterion

/-! # Fundamental sequences at all direct expansions of SRO -/
namespace Ytosk.Inverse.Markers
open T Relation
open Forest (valuation ix ix_succ ix_mono ix_inj)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

def F (k : Nat) (x : T) := psi z (tw x (k+1)) z

def seq (k : Nat) : Nat → T
  | 0 => w2
  | n+1 => F k (seq k n)

def top (k : Nat) := psi z (tw one (k+2)) z

variable {k n i : Nat} {x y : T}

theorem tw_lt (h : x < y) (i : Nat) : tw x i < tw y i := by
  induction i with
  | zero => exact h
  | succ i ih => exact psi_lt_psi.mpr (.inl ih)

theorem F_lt (k : Nat) (h : x < y) : F k x < F k y :=
  psi_lt_psi.mpr (.inr (.inl ⟨rfl,tw_lt h _⟩))

theorem tw_snoc (x : T) (i : Nat) : tw (Om x) i = tw x (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun b => psi b z z) ih

theorem top_eq (k : Nat) : top k = F k (Om one) := by
  unfold F top
  rw [tw_snoc]

theorem seq_lt_top (k n : Nat) : seq k (n+1) < top k := by
  rw [seq,top_eq]
  apply F_lt
  cases n with
  | zero => rw [seq]; decide
  | succ n => exact psi_lt_psi.mpr (.inl (by decide : z < one))

theorem grows (k : Nat) : StrictMono (seq k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero =>
    have hh : w2 < tw w2 1 := by decide
    have he : StrictMono (tw w2) := by
      apply strictMono_nat_of_lt_succ
      intro i
      induction i with
      | zero => exact hh
      | succ i ih => exact psi_lt_psi.mpr (.inl ih)
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(show two < w2 by decide).trans (he (show 0 < k+1 by omega))⟩))
  | succ n ih => exact F_lt k ih

theorem seq_pos (k n : Nat) : one < seq k n :=
  lt_of_lt_of_le (by decide : one < w2) ((grows k).monotone (Nat.zero_le n))

theorem tw_ge (i : Nat) (hx : one < x) : one < tw x i := by
  induction i with
  | zero => exact hx
  | succ i ih => exact psi_lt_psi.mpr (.inl ((by decide : z < one).trans ih))

theorem tw_ot (h : isOT x = true) (i : Nat) : isOT (tw x i) = true := by
  induction i with
  | zero => exact h
  | succ i ih => simp [tw,isOT,comps,ih]

theorem tw_comps (i : Nat) (h : z < y) (hc : ∀ g ∈ comps z x, g < y) :
    ∀ g ∈ comps z (tw x i), g < y := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    intro g hg
    simp [tw,comps,lt_z_false] at hg
    rcases hg with rfl|hg
    · exact h
    · exact ih g hg

theorem seq_ot (k n : Nat) : isOT (seq k n) = true ∧
    ∀ g ∈ comps z (seq k n), g < tw (seq k n) (k+1) := by
  have ht (n : Nat) : z < tw (seq k n) (k+1) := z_lt_psi _ _ _
  induction n with
  | zero =>
    refine ⟨by rw [seq]; decide,?_⟩
    intro g hg
    have hh : g < w2 := comps_tw_lt (β := w2) (.inr rfl) z 0 g hg
    have h1 : w2 < tw (seq k 0) (k+1) :=
      psi_lt_psi.mpr (.inl ((by decide : z < one).trans (tw_ge k (seq_pos _ _))))
    exact hh.trans h1
  | succ n ih =>
    have hh := tw_comps (k+1) (ht n) ih.2
    refine ⟨isOT_psi_iff.mpr ⟨rfl,tw_ot ih.1 _,rfl,z_le _,hh⟩,?_⟩
    intro g hg
    have he := tw_lt (grows k (Nat.lt_succ_self n)) (k+1)
    simp [seq,F,comps,lt_z_false] at hg
    rcases hg with rfl|hg
    · exact he
    exact (hh _ hg).trans he

theorem fixed (k n i : Nat) :
    omega (tw (seq k (n+1)) i) = tw (seq k (n+1)) i := by
  cases i with
  | zero =>
    have ht := tw_ge k (seq_pos k n)
    have he : ¬ tw (seq k n) (k+1) < Om one := by
      exact (psi_lt_psi.mpr (.inl ht)).not_gt
    have hl : ¬ F k (seq k n) < E0 := by
      intro hg; exact he (lt_E0_iff.mp hg).2
    have ho := (seq_ot k (n+1)).1
    change isOT (psi z (tw (seq k n) (k+1)) z) = true at ho
    change omega (psi z (tw (seq k n) (k+1)) z) = _
    rw [omega_big ho hl]
    have hh : split (tw (seq k n) (k+1)) (psi (succ z) z z) =
        (tw (seq k n) (k+1),z) := by
      rw [tw,split,if_neg (show ¬ lt (psi (tw (seq k n) k) z z) (psi (succ z) z z) = true from he)]; rfl
    rw [hh]; simp only [if_true,app_z_right]; rfl
  | succ i =>
    have ht := tw_ge i (seq_pos k (n+1))
    have he : ¬ tw (seq k (n+1)) (i+1) < E0 :=
      (psi_lt_psi.mpr (.inl ((by decide : z < one).trans ht))).not_gt
    have ho := tw_ot (seq_ot k (n+1)).1 (i+1)
    rw [tw,omega_big ho he]; rfl


theorem top_ot (k : Nat) : isOT (top k) = true := isOT_psi_tw (.inl rfl) _ rfl _

theorem top_cof (k : Nat) : cof (top k) = .omega := by
  have hs : isSucc (tw one (k+2)) = false := by
    simp [tw,isSucc,last,one]
  rw [top,cof,if_neg (tw_ne_z (.inl rfl) _),if_neg (by rw [hs]; decide),cof_tw_one]; rfl

theorem fs_lt (k n : Nat) : fs (top k) (natT n) < seq k (n+1) := by
  have hh (x : T) : fs (tw one (k+2)) x = tw x (k+1) := by
    rw [← fsD_eq_fs (cof_tw_one _) _,fsD_tw_one]
  have hg : gam z (tw one (k+2)) n < seq k n := by
    induction n with
    | zero => rw [seq]; exact z_lt_psi _ _ _
    | succ n ih => rw [gam,hh,seq]; exact F_lt k ih
  rw [top,fs_psi_diag (tw_ne_z (.inl rfl) _) (cof_tw_one _) (by decide),hh,seq]
  exact F_lt k hg

theorem cofinal (hx : isOT x = true) (ht : x < top k) (n : Nat) :
    ∃ m, n ≤ m ∧ x < seq k (m+1) := by
  obtain ⟨i,hi⟩ := fs_cof_omega _ (top_ot k) (top_cof k) _ hx ht
  exact ⟨max n i,le_max_left _ _,(hi.trans (fs_lt _ _)).trans_le
    ((grows k).monotone (by omega))⟩


def A (k : Nat) := Snoc.first (k+1)
def B (k n : Nat) := trio.step (A k) n
def Formula (k : Nat) := ∀ n, (valuation (B k (n+1)).1).o 0 = seq k (n+1)

theorem eval_top (k : Nat) : evaluate (A k).1 = top k :=
  val_unique (evaluate_val (A k).2.1 (A k).2.2) (sro_step_val k)

theorem prior (k n : Nat) : evaluate (expand SRO k) < seq k (n+1) := by
  have hg := F_lt k (show one < seq k n from seq_pos _ _)
  rw [seq]
  refine lt_of_le_of_lt ?_ hg
  cases k with
  | zero => decide
  | succ k => exact (eval_top k).le

theorem next {M : Mat} {x : T} {i l : Nat} (hi : i < l) (hx : x ≤ evaluate (expand M i))
    (hb : ∀ j, j < i → evaluate (expand M j) < x) : nextIndex x M l = some i := by
  have hn : nextIndex x M i = none := by
    apply List.find?_eq_none.mpr
    intro j hj
    exact fun e => (hb j (List.mem_range.mp hj)).not_ge (of_decide_eq_true e)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold nextIndex at *
  rw [List.range_add,List.range_succ,List.find?_append,List.find?_append,hn]
  simp [hx]

theorem hits (he : ∀ n, evaluate (B k (n+1)).1 = seq k (n+1))
    (hz : evaluate (B k 0).1 = z) (n : Nat) :
    ∃ a : exbOT.State, readTerm a.1 = seq k (n+1) ∧ Criterion.Hit a (B k (n+1)) := by
  have ho := (seq_ot k (n+1)).1
  have hx : seq k (n+1) < Om one := psi_lt_psi.mpr (.inl (by decide : z < one))
  let a : exbOT.State := ⟨writeTerm (seq k (n+1)),(read_ot _).mp (by rw [read_write]; exact ho),
    (read_lt _ _).mp (by rw [read_write]; exact hx)⟩
  have ha : readTerm a.1 = seq k (n+1) := read_write _
  refine ⟨a,ha,k+n+4,?_⟩
  have h1 : nextIndex (seq k (n+1)) SRO (k+n+4) = some (k+1) := by
    refine next (by omega) ?_ ?_
    · change _ ≤ evaluate (A k).1; rw [eval_top]; exact (seq_lt_top k n).le
    intro i hi
    have ht : StrictMono (fun j => evaluate (expand SRO j)) :=
      strictMono_nat_of_lt_succ Search.base_lt
    exact (ht.monotone (show i ≤ k by omega)).trans_lt (prior k n)
  have h2 : nextIndex (seq k (n+1)) (A k).1 (k+n+3) = some (n+1) := by
    refine next (by omega) ?_ ?_
    · change _ ≤ evaluate (B k (n+1)).1; rw [he]
    intro i hi
    change evaluate (B k i).1 < _
    cases i with
    | zero => rw [hz]; exact z_lt_psi _ _ _
    | succ i => rw [he]; exact grows k hi
  unfold search
  rw [ha,searchFrom,if_neg (fun h => h.1 rfl),h1]
  change searchFrom _ (A k).1 (k+n+3) = _
  rw [searchFrom,if_neg (fun h => (seq_lt_top k n).ne (h.2.symm.trans (eval_top k))),h2]
  change searchFrom _ (B k (n+1)).1 (k+n+2) = _
  rw [searchFrom,if_pos ⟨(B k (n+1)).2.2,he n⟩]

theorem pass (he : ∀ n, evaluate (B k (n+1)).1 = seq k (n+1))
    (hz : evaluate (B k 0).1 = z) : Criterion.Test (Common.marker k) (A k) := by
  intro b hb n
  have hl := (read_lt _ _).mpr hb
  unfold Common.marker at hl
  rw [read_write] at hl
  obtain ⟨m,hm,hm'⟩ := cofinal ((read_ot _).mpr b.2.1) hl n
  obtain ⟨c,hc,hh⟩ := hits he hz m
  refine ⟨c,_,hh,Term.le_iff_lt_or_eq.mpr (.inl ((read_lt _ _).mp (hc.symm ▸ hm'))),?_,
    Criterion.not_lex (BMRank.le (expansion_reach (A k) (show n ≤ m+1 by omega)))⟩
  apply (read_lt _ _).mp
  unfold Common.marker
  rw [read_write,hc]; exact seq_lt_top k m



namespace Shift
open Graft

variable {P M : Mat} {i j : Nat}

/-- Enough parent information to shift the same suffix repeatedly. -/
structure Weak (M : Mat) : Prop where
  first : 0 < M.length → entry M 2 0 = 0
  exists1 : ∀ i, i < M.length → entry M 1 i ≠ 0 → ∃ j, par M 1 i = some j

theorem base (hi : SInvX M) : Weak M :=
  ⟨fun h => (z0ok_of hi.r01 hi.r12 0 h hi.e00).2,
    fun _ _ he => par1_exists hi.e00 hi.r01 (Nat.pos_of_ne_zero he)⟩

theorem shift (h : Weak M) : Weak (graft [] M) := by
  constructor
  · intro hh
    have hl : 0 < M.length := by simpa [len] using hh
    exact (p2 (P := []) hl).trans (h.first hl)
  · intro i hi he
    have hl : i < M.length := by simpa [len] using hi
    have ht : entry M 1 i ≠ 0 := by
      intro e
      apply he
      simpa [ix] using (p1 (P := []) hl).trans e
    obtain ⟨j,hj⟩ := h.exists1 i hl ht
    exact ⟨_,by simpa [ix] using (par1 (P := []) hl).mpr hj⟩

theorem upgrade_iff (h : Weak M) (hi : i < M.length) (hj : j < M.length) :
    upg (graft P M) (ix P i) = some (ix P j) ↔ upg M i = some j := by
  by_cases hs : i+1 < M.length
  · by_cases he : entry M 1 i = 0 ∨ entry M 2 i = 1
    · simp only [upg, p1 hi, p2 hi]
      rcases he with e | e <;> simp [e]
    have hi1 : entry M 1 i ≠ 0 := fun e => he (.inl e)
    obtain ⟨m,hm⟩ := h.exists1 i hi hi1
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
    obtain ⟨p,hp,_⟩ := anc0_par_exists (anc0_of_par _ 1 m i hm) hl.ne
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

theorem upgrade (h : Weak M) (hi : i < M.length) :
    upg (graft P M) (ix P i) = (upg M i).map (ix P) := by
  cases hu : upg M i with
  | some j => exact (Shift.upgrade_iff h hi (upg_lt hi hu)).mpr hu
  | none =>
    cases he : upg (graft P M) (ix P i) with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,hj,_⟩ := upg_spec he
      have h1 := (upg_e12 he).1
      rw [p1 hi] at h1
      obtain ⟨p,hp⟩ := h.exists1 i hi h1
      rw [(par1 hi).mpr hp] at hm
      cases hm
      have hl := par_lt _ _ _ _ hj
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show P.length ≤ j by unfold ix at hl; omega)
      have e : j = ix P k := hk
      rw [e] at he
      have he' := (Shift.upgrade_iff h hi (glength.mp (upg_lt (glength.mpr hi) he))).mp he
      rw [hu] at he'; contradiction

theorem is_upgrade (h : Weak M) (hi : i < M.length) :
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
      exact h.first hi
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    have e : j = ix P k := hk
    rw [e] at hu hj
    exact ⟨k, glength.mp hj, (Shift.upgrade_iff h (glength.mp hj) hi).mp hu⟩
  · rintro ⟨j,hj,hu⟩
    exact ⟨ix P j, glength.mpr hj, (Shift.upgrade_iff h hj hi).mpr hu⟩

theorem inner {ρ : Valn} (h : Weak M) (hc : Cons (graft P M) ρ) :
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
      simp only [Function.comp_apply, cnt, bump_iff hi hl, Shift.is_upgrade h hl, Graft.top_eq hl, inside]
    rw [he] at ho; exact ho
  · rw [vRhs, p1 hi, p2 hi] at hv
    rw [vRhs]
    by_cases hz : entry M 1 i = 0
    · rw [if_pos hz] at hv ⊢; exact hv
    obtain ⟨m,hm⟩ := h.exists1 i hi hz
    rw [if_neg hz, (par1 hi).mpr hm, vOpt, Shift.upgrade h hi, kids, List.map_map] at hv
    rw [if_neg hz,hm,vOpt]
    have he : (children M i).map (bumpTerm (graft P M) ρ (ix P i) ∘ ix P) =
        (children M i).map (bumpTerm M (inside P ρ) i) := by
      apply List.map_congr_left
      intro j hj
      simp only [Function.comp_apply, bumpTerm, bump_iff hi (mem_children hj).2, kids, List.map_map]
      rfl
    rw [he] at hv
    cases hu : upg M i <;> rw [hu] at hv <;> exact hv



end Shift

def width (k : Nat) := 3*(k+1)
def chunk (k : Nat) := Mlen (width k)
def shift (M : Mat) := Graft.graft [] (Graft.graft [] M)
def push (k : Nat) (M : Mat) := Graft.graft (chunk k) (shift M)
def copies (k n : Nat) := (List.range n).flatMap fun j =>
  (chunk k).map fun c => (c.1 + j * 3,c.2)

theorem expand_A (k n : Nat) : (B k n).1 = copies k n := by
  change expand (expand SRO (k+1)) n = _
  rw [expand_SRO_eq,Nat.add_comm 1]
  let L := width k
  change expand (Mlen (L+1)) n = _
  have hL : 3 ≤ L := by unfold L width; omega
  have hc : col (Mlen (L+1)) L = (3,1,0) := by
    rw [Mlen_col (by omega)]
    unfold bcol
    simp [show L ≠ 0 by omega,show (L-1)%3 = 2 by unfold L width; omega]
  have hx : (Mlen (L+1)).length-1 = L := by simp
  have ht : TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length-1) = 1 := by
    rw [hx]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col hc,e1_of_col hc]; rfl
  have hr : par (Mlen (L+1)) (TRIO.srow (Mlen (L+1)) ((Mlen (L+1)).length-1))
      ((Mlen (L+1)).length-1) = some 0 := by
    rw [ht,hx]; exact Mlen_par1 (by omega) (by omega)
  rw [expand_eq_gexp _ n (by simp; omega) (fun h => by
    have := h.1; rw [hx,← entry_eq,e0_of_col hc] at this; contradiction) hr,ht,hx]
  have he (a : Nat) : TRIO.gcopy (Mlen (L+1)) 0 L 3 0 a =
      (Mlen L).map fun c => (c.1+a*3,c.2) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < L := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,Nat.zero_add,
      ite_self,Nat.add_zero,← entry_eq]
    have hl' : j < (Mlen L).length := by simpa using hl
    have hcol : col (Mlen (L+1)) j = (Mlen L)[j] := by
      rw [← col_take _ hl,Mlen_take (by omega)]
      simp [col,List.getD_eq_getElem?_getD,hl]
    rw [← hcol]; rfl
  have hz : entry (Mlen (L+1)) 0 0 = 0 := by rw [Mlen_e0 (by omega)]; rfl
  simp only [TRIO.gexp,TRIO.gcopies,Nat.sub_zero,List.take_zero,List.nil_append,← entry_eq,
    e0_of_col hc,hz,show (0 : Nat) < 1 by decide,if_true,lt_self_iff_false,if_false,he]
  rfl

theorem B_zero (k : Nat) : (B k 0).1 = [] := by rw [expand_A]; rfl

theorem B_succ (k n : Nat) : (B k (n+1)).1 = push k (B k n).1 := by
  rw [expand_A,expand_A]
  simp only [copies,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
    push,shift,Graft.graft,List.nil_append,List.map_flatMap,List.map_map]
  simp [Function.comp_def,Lift.up,Nat.succ_mul,Nat.add_assoc]


variable {M : Mat} {ρ : Valn}

structure Frame (M : Mat) (k : Nat) : Prop where
  size : width k < M.length
  pre : M.take (width k) = chunk k
  edge : entry M 0 (width k) = 3
  past : ∀ j, width k < j → j < M.length → 3 < entry M 0 j
  safe : ∀ j i, width k ≤ j → j < M.length → upg M j = some i → width k ≤ i

theorem push_frame (k : Nat) (ha : Forest.Atomic M) (hs : SInvX M) :
    Frame (push k M) k := by
  have hh : (chunk k).length = width k := Mlen_length
  have hp := List.length_pos_iff.mpr ha.1
  have he : (push k M).length = width k + M.length := by
    simp [push,shift,Graft.len,hh]
  have ht (j : Nat) (hj : j < M.length) :
      entry (push k M) 0 (width k+j) = entry M 0 j + 3 := by
    have h1 := Graft.glength (P := []) |>.mpr hj
    have h2 := Graft.glength (P := []) |>.mpr h1
    have h3 := Graft.p0 (P := chunk k) h2
    rw [Graft.p0 h1,Graft.p0 hj] at h3
    simpa [push,shift,ix,hh] using h3
  refine ⟨by omega,by rw [← hh]; exact List.take_left,?_,?_,?_⟩
  · simpa [hs.e00] using ht 0 hp
  · intro j hj hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    rw [ht j (by omega)]
    have := ha.2 j (by omega) (by omega); omega
  · intro j i hj hl hu
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hw : Shift.Weak (shift M) := Shift.shift (Shift.shift (Shift.base hs))
    have hj' : j < (shift M).length := by simp [shift,Graft.len]; omega
    have h := Shift.upgrade (P := chunk k) hw hj'
    rw [ix,hh] at h
    rw [push,h] at hu
    simp [ix,hh] at hu
    obtain ⟨_,_,_⟩ := hu
    omega

namespace Frame

variable (h : Frame M k)
include h

theorem col' (hi : i < width k) : col M i = col (chunk k) i := by
  rw [← col_take _ hi,h.pre]

theorem ent (hi : i < width k) (r : Nat) : entry M r i = entry (chunk k) r i := by
  rw [← entry_take _ _ hi,h.pre]

theorem row1 (hi : i < width k) (hp : 0 < i) : entry M 1 i = 1 := by
  rw [h.ent hi,chunk,Mlen_e1 hi,if_neg hp.ne']

theorem par1 (hi : i < width k) (hp : 0 < i) : par M 1 i = some 0 := by
  rw [← par_take _ _ _ hi,h.pre]
  exact Mlen_par1 hi hp

theorem zero (hc : Cons M ρ) : ρ.v 0 = z := by
  have hh : 0 < width k := by unfold width; omega
  rw [(hc 0 (hh.trans h.size)).2,vRhs,h.ent hh,chunk,Mlen_e1 hh,if_pos rfl]; rfl

theorem kids (hi : i+1 < width k) : children M i = children (chunk k) i := by
  rw [← h.pre,children_take,eq_comm,List.filter_eq_self]
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  apply decide_eq_true
  by_contra hlt
  obtain ⟨_,_,hs⟩ := (par0_spec M).mp hp
  rcases Nat.eq_or_lt_of_le (le_of_not_gt hlt) with rfl|hh
  · have he := hs (width k-1) (by omega) (by omega)
    rw [h.edge,h.ent (by omega),chunk,Mlen_e0 (by omega),if_neg (by omega)] at he
    unfold width at he; omega
  have he := hs (width k) (by omega) hh
  have := h.past j hh hl
  rw [h.edge] at he; omega

theorem last_kids : children M (width k-1) = [width k] := by
  have hw : 3 ≤ width k := by unfold width; omega
  apply children_eq_of (by simp)
  intro j
  rw [List.mem_singleton]
  constructor
  · rintro ⟨hj,hp⟩
    obtain ⟨hl,_,hs⟩ := (par0_spec M).mp hp
    by_contra hn
    have he := hs (width k) (by omega) (by omega)
    rw [h.edge] at he
    have := h.past j (by omega) hj; omega
  rintro rfl
  refine ⟨h.size,(par0_spec M).mpr ⟨by omega,?_,fun _ _ _ => by omega⟩⟩
  rw [h.edge,h.ent (by omega),chunk,Mlen_e0 (by omega),if_neg (by omega)]
  unfold width; omega

theorem old (hi : i < width k) : isUpg M i = isUpg (chunk k) i := by
  apply Bool.eq_iff_iff.mpr
  rw [← h.pre,isUpg_take M h.size.le]
  unfold isUpg
  rw [List.any_eq_true]
  have := h.size
  constructor
  · rintro ⟨j,hj,hu⟩
    have h' : upg M j = some i := by simpa using hu
    refine ⟨j,?_,h'⟩
    have hj' : j < width k := by
      by_contra he
      exact hi.not_ge (h.safe j i (by omega) (List.mem_range.mp hj) h')
    by_contra he
    have hh : entry M 2 j = 1 := by
      rw [h.ent hj',chunk,Mlen_e2 hj',if_neg (by unfold width at *; omega),
        if_neg (by unfold width at *; omega)]
    rw [upg,if_pos (.inr (.inl hh))] at h'; contradiction
  · rintro ⟨j,hj,hu⟩
    exact ⟨j,List.mem_range.mpr (by omega),by simp [hu]⟩


theorem bumpA (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    col M (i+1) = bump M i := by
  rw [h.col' hi,← bump_take _ (by omega : i < width k),h.pre]
  exact (Mlen_col_eq_bump hi hp rfl).mpr hr

theorem subA (hc : Cons M ρ) (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    ρ.v i = sf (omega (sumN [one,omega (sumN ((children M (i+1)).map ρ.o))])) := by
  have hl : i < width k := by omega
  have he : entry M 2 i = 1 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg hp.ne',if_neg (by omega)]
  rw [(hc i (hl.trans h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_neg one_ne_zero,
    h.par1 hl hp,vOpt,h.zero hc,add_z_left,h.kids hi,chunk,
    Mlen_children_AB hi hp (by omega),List.map_singleton,bumpTerm,if_pos (h.bumpA hi hp hr)]

theorem outD (hc : Cons M ρ) (hi : i+1 < width k) (hp : 0 < i) (hr : (i-1)%3 = 2)
    {m : Nat} (hv : ρ.v (i+1) = tw (seq k (n+1)) m) :
    ρ.o i = tw (seq k (n+1)) (m+1) := by
  have hl : i < width k := by omega
  have he : entry M 2 i = 0 := by
    rw [h.ent hl,chunk,Mlen_e2 hl,if_neg hp.ne',if_pos hr]
  have hu : upg M i = some (i+1) := by
    rw [← upg_take _ hi,h.pre]
    exact Mlen_upg_D hi hp hr
  have hv' : ρ.v i = tw (seq k (n+1)) m := by
    rw [(hc i (hl.trans h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_pos rfl,
      h.par1 hl hp,vOpt,h.zero hc,add_z_left,hu]
    simp only [hv]
    have hh : last (tw (seq k (n+1)) m) = tw (seq k (n+1)) m := by cases m <;> rfl
    rw [hh,sf_ot (tw_ot (seq_ot k (n+1)).1 m)]
  rw [(hc i (hl.trans h.size)).1,oRhs,hv',h.kids hi,chunk,
    Mlen_children_nil (.inr (.inl ⟨hp,hr⟩)),List.map_nil,sumN_nil]
  exact sf_ot (tw_ot (seq_ot k (n+1)).1 (m+1))

theorem subs (hc : Cons M ρ) (hv : ρ.o (width k) = seq k (n+1)) :
    ∀ m i, i + 3*m + 2 = width k → 0 < i → ρ.v i = tw (seq k (n+1)) m := by
  have run (m : Nat) (i : Nat) (hi : i + 3*m + 2 = width k) (hp : 0 < i)
      (he : sumN ((children M (i+1)).map ρ.o) = tw (seq k (n+1)) m) :
      ρ.v i = tw (seq k (n+1)) m := by
    have ho := tw_ot (seq_ot k (n+1)).1 m
    have hs : Single (tw (seq k (n+1)) m) := by
      refine ⟨ho,?_⟩
      cases m with
      | zero => exact ⟨z,tw (seq k n) (k+1),rfl⟩
      | succ m => exact ⟨tw (seq k (n+1)) m,z,rfl⟩
    rw [h.subA hc (by omega) hp (by unfold width at hi; omega),he,fixed,
      sumN_one_cons_gt hs (tw_ge m (seq_pos _ _)),sumN_single ho,fixed,sf_ot ho]
  intro m
  induction m with
  | zero =>
    intro i hi hp
    apply run 0 i hi hp
    rw [show i+1 = width k-1 by omega,h.last_kids,List.map_singleton,hv,
      sumN_single (seq_ot _ _).1]; rfl
  | succ m ih =>
    intro i hi hp
    apply run (m+1) i hi hp
    have h1 : i+1+1 < width k := by omega
    rw [h.kids h1,chunk,Mlen_children_AB h1 (by omega) (by unfold width at hi; omega),
      List.map_singleton,h.outD hc (by omega) (by omega) (by unfold width at hi; omega)
        (ih _ (by omega) (by omega)),sumN_single (tw_ot (seq_ot _ _).1 _)]

theorem result (hc : Cons M ρ) (hv : ρ.o (width k) = seq k (n+1)) :
    ρ.o 0 = seq k (n+2) := by
  have hw : 3 ≤ width k := by unfold width; omega
  have hl : 1+1 < width k := by omega
  have h1 : ρ.o 1 = tw (seq k (n+1)) (k+1) := by
    have hj := h.subs hc hv k 1 (by unfold width; omega) (by decide)
    rw [(hc 1 (lt_trans (by omega) h.size)).1,oRhs,hj,h.kids hl,chunk,
      Mlen_children_AB hl (by decide) (by decide),List.map_singleton,cnt,
      if_pos (h.bumpA hl (by decide) rfl),sumN_single rfl]
    exact sf_ot (tw_ot (seq_ot _ _).1 (k+1))
  obtain ⟨l,he,ht⟩ := Mlen_children_0 (show 2 ≤ width k by omega)
  have hr : cnt M ρ 0 1 = ρ.o 1 := by
    have hh : col M 1 ≠ bump M 0 := by
      rw [h.col' (by omega),← bump_take M (by omega : 0 < width k),h.pre]
      exact Mlen_bump_root
    have hu : isUpg M 1 ≠ true := by
      rw [h.old (by omega),chunk,ne_eq,Mlen_isUpg]; omega
    rw [cnt,if_neg hh,if_neg (fun g => hu g.1)]
  rw [(hc 0 (lt_trans (by omega) h.size)).1,oRhs,h.zero hc,h.kids (by omega),chunk,he,
    List.map_cons,hr,h1]
  rw [sumN_cons_zeros (tw_ot (seq_ot _ _).1 (k+1)) ?_]
  · exact sf_ot (seq_ot k (n+2)).1
  intro t ht'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨h4,hb,hm⟩ := ht j hj
  have hu : isUpg M j = true := by rw [h.old hb]; exact Mlen_isUpg.mpr (ht j hj)
  have ha : j+1 < width k := by unfold width at *; omega
  have hz : topped M j = true := by
    rw [topped,h.kids ha,chunk,Mlen_children_AB ha (by omega) (by omega)]
    simp [h.bumpA ha (by omega) hm]
  simp [cnt,hu,hz]

end Frame


theorem chunk_atom (k : Nat) : Forest.Atomic (chunk k) := by
  refine ⟨List.length_pos_iff.mp (by simp [chunk,width]),?_⟩
  intro i hi hl
  rw [chunk,Mlen_length] at hl
  exact Mlen_e0_pos hl hi

theorem B_atomic (k n : Nat) : Forest.Atomic (B k (n+1)).1 := by
  rw [B_succ]; exact Graft.atomic (chunk_atom k)

theorem B_one (k : Nat) : (B k 1).1 = chunk k := by
  rw [B_succ,B_zero]; simp [push,shift,Graft.graft]

theorem root_val {k n : Nat} (hc : Cons (B k (n+1)).1 ρ) :
    ρ.o 0 = seq k (n+1) := by
  induction n generalizing ρ with
  | zero =>
    rw [B_one,chunk] at hc
    have hf : BaseFit (width k) w2 := .inr ⟨by unfold width; omega,rfl⟩
    have hl : 1 < width k := by unfold width; omega
    have he := (cons_unique hc (bval_cons hf) (brk_rk le_rfl) 0 (by simp; omega)).1
    rw [he,bval_o0,if_pos hl,show Kd (width k) 1 = k by unfold Kd width; omega]
    rfl
  | succ n ih =>
    have hs := ((sInvX_std' (B k (n+1)).2.1).resolve_left (B k (n+1)).2.2)
    rw [B_succ] at hc
    have hw := Shift.base hs
    have hv := ih (Shift.inner hw (Shift.inner (Shift.shift hw)
      (Shift.inner (Shift.shift (Shift.shift hw)) hc)))
    apply (push_frame k (B_atomic k n) hs).result hc
    simpa [Graft.inside,ix,chunk] using hv

theorem formula (k : Nat) : Formula k :=
  fun n => root_val (Forest.consistent (B k (n+1)).2.1 (B k (n+1)).2.2)

theorem value (k n : Nat) : evaluate (B k (n+1)).1 = seq k (n+1) := by
  have hs := (B k (n+1)).2
  have he := formula k n
  have hr := Forest.atom (Forest.consistent hs.1 hs.2) (B_atomic k n) hs.1 hs.2
    (by rw [he]; exact (seq_ot k (n+1)).1)
  exact (hr.value hs.1 hs.2).trans he

theorem empty (k : Nat) : evaluate (B k 0).1 = z := by rw [B_zero]; rfl

theorem all_hits (k n : Nat) :
    ∃ a : exbOT.State, readTerm a.1 = seq k (n+1) ∧ Criterion.Hit a (B k (n+1)) :=
  hits (value k) (empty k) n

theorem all_pass (k : Nat) : Criterion.Test (Common.marker k) (A k) :=
  pass (value k) (empty k)

theorem bounds (k : Nat) : Remaining.At (A k).1 := by
  refine ⟨by rw [eval_top]; exact top_ot k,?_⟩
  intro n
  refine ⟨n+2,le_rfl,?_,?_⟩
  · change fs (evaluate (A k).1) (natT n) ≤ evaluate (B k (n+2)).1
    rw [eval_top,value]
    exact ((fs_lt k n).trans (grows k (by omega : n+1 < n+2))).le
  · change evaluate (B k (n+2)).1 < evaluate (A k).1
    rw [value,eval_top]; exact seq_lt_top _ _


theorem direct_step (k n : Nat) :
    evaluate (expand (expand SRO (k+1)) n) < evaluate (expand SRO (k+1)) := by
  change evaluate (B k n).1 < evaluate (A k).1
  rw [eval_top]
  cases n with
  | zero => rw [empty]; exact z_lt_psi _ _ _
  | succ n => rw [value]; exact seq_lt_top _ _

theorem cofinal_step (k : Nat) (hx : isOT x = true)
    (ht : x < evaluate (expand SRO (k+1))) (d : Nat) :
    ∃ n ≥ d, x < evaluate (expand (expand SRO (k+1)) n) := by
  change x < evaluate (A k).1 at ht
  rw [eval_top] at ht
  obtain ⟨m,hm,hl⟩ := cofinal hx ht d
  exact ⟨m+1,by omega,hl.trans_le (value k m).symm.le⟩

theorem test_iff : Forest.Complete ↔
    ∀ (a : exbOT.State) (C : trio.State), Criterion.Hit a C →
      Powers.ceiling < readTerm a.1 → (∀ k, C ≠ A k) → Criterion.Test a C := by
  refine ⟨fun h a C hh _ _ => Criterion.pass_iff.mpr h _ _ hh,fun h => Criterion.pass_iff.mp ?_⟩
  intro a C hh
  rcases lt_or_ge Powers.ceiling (readTerm a.1) with hl|hl
  · by_cases he : ∃ k, C = A k
    · obtain ⟨k,rfl⟩ := he
      have hg : Criterion.Hit (Common.marker k) (A k) := ⟨_,Search.marker k⟩
      rw [hh.inj hg]
      exact all_pass k
    exact h a C hh hl (not_exists.mp he)
  exact Criterion.test_below hh hl

theorem base_terms {L : Nat} {β : T} (hf : BaseFit L β) (hL : 2 ≤ L)
    (hc : Cons (Mlen L) ρ) :
    isOT (ρ.o 0) = true ∧
      isOT (sumN ((children (Mlen L) 0).map (cnt (Mlen L) ρ 0))) = true := by
  have he := cons_unique hc (bval_cons hf) (brk_rk le_rfl)
  refine ⟨by rw [(he _ (by simp; omega)).1]; exact bval_ot_o hf (by omega),?_⟩
  have hm : (children (Mlen L) 0).map (cnt (Mlen L) ρ 0) =
      (children (Mlen L) 0).map (cnt (Mlen L) (bval L β) 0) := by
    apply List.map_congr_left
    intro i hi
    rw [cnt,cnt,(he i (mem_children hi).2).1]
  obtain ⟨l,hl,ht⟩ := Mlen_children_0 hL
  have ho := bval_ot_o hf (show 1 < L by omega)
  rw [hm,hl,List.map_cons,cnt_root (by rw [hl];simp),if_pos rfl,sumN_cons_zeros ho ?_]
  · exact ho
  intro t ht'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
  rw [cnt_root (by rw [hl]; exact List.mem_cons_of_mem _ hj),if_neg (by have := ht j hj; omega)]

theorem direct_ready (k : Nat) (h : Forest.Earlier (A k)) : Snoc.Ready (A k).1 := by
  have hh : isOT ((valuation (A k).1).o 0) = true ∧ isOT (Snoc.arg (A k).1) = true := by
    have hv : ∀ σ, Cons (A k).1 σ → isOT (σ.o 0) = true ∧
        isOT (sumN ((children (A k).1 0).map (cnt (A k).1 σ 0))) = true := by
      intro σ
      change Cons (expand SRO (k+1)) σ → _ ∧
        isOT (sumN ((children (expand SRO (k+1)) 0).map (cnt (expand SRO (k+1)) σ 0))) = true
      rw [expand_SRO_eq]
      exact base_terms (β := one) (.inl ⟨by omega,rfl⟩) (by omega)
    exact hv _ (Forest.consistent (A k).2.1 (A k).2.2)
  exact ⟨Forest.certify h (Forest.base _) hh.1 (bounds _),hh.2⟩

theorem complete_of_core (h : ∀ C : trio.State, Forest.Earlier C → Limit.Core C →
    (∀ k, C ≠ A k) → Snoc.Ready C.1) : Forest.Complete := by
  apply Limit.complete_of_core
  intro C ih hc
  by_cases he : ∃ k, C = A k
  · obtain ⟨k,rfl⟩ := he
    exact direct_ready k ih
  exact h C ih hc (not_exists.mp he)


end Ytosk.Inverse.Markers

#print axioms Ytosk.Inverse.Markers.formula
#print axioms Ytosk.Inverse.Markers.value
#print axioms Ytosk.Inverse.Markers.direct_step
#print axioms Ytosk.Inverse.Markers.cofinal_step
#print axioms Ytosk.Inverse.Markers.bounds
#print axioms Ytosk.Inverse.Markers.all_hits
#print axioms Ytosk.Inverse.Markers.all_pass
#print axioms Ytosk.Inverse.Markers.test_iff
#print axioms Ytosk.Inverse.Markers.complete_of_core
