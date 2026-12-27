import Inverse.Snoc

/-! # Ordinal arithmetic of the three-row BM4 rank, independently of valuation -/
namespace Ytosk.Inverse.BMRank
open Relation Forest Googology Ordinal
open scoped Ordinal

noncomputable def rank (A : trio.State) : Ordinal.{0} := Rewrite.rank bm4_wf A


variable {A B C : trio.State}

theorem eqn (A : trio.State) (ha : A.1 ≠ []) :
    rank A = ⨆ n : Nat, Order.succ (rank (trio.step A n)) := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  unfold rank
  simp only [Rewrite.rank_def]
  rw [IsWellFounded.rank_eq]
  apply le_antisymm
  · refine Ordinal.iSup_le ?_
    rintro ⟨_,_,n,rfl⟩
    exact Ordinal.le_iSup (fun n => Order.succ (IsWellFounded.rank trio.Rel (trio.step A n))) n
  · apply Ordinal.iSup_le
    intro n
    exact Ordinal.le_iSup (fun b : {B // trio.Rel B A} =>
      Order.succ (IsWellFounded.rank trio.Rel b.1)) ⟨_,ha,n,rfl⟩

theorem empty (ha : A.1 = []) : rank A = 0 := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  apply le_antisymm _ zero_le
  rw [rank,Rewrite.rank_def,IsWellFounded.rank_eq]
  apply Ordinal.iSup_le
  exact fun b => (b.2.1 ha).elim

theorem decrease (hr : trio.Rel A B) : rank A < rank B := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rw [rank,rank,Rewrite.rank_def,Rewrite.rank_def]
  exact IsWellFounded.rank_lt_of_rel hr

theorem lt (hr : TransGen trio.Rel A B) : rank A < rank B := by
  induction hr with
  | single h => exact decrease h
  | tail _ h ih => exact lt_trans ih (decrease h)

theorem le (hr : ReflTransGen trio.Rel A B) : rank A ≤ rank B := by
  rcases reflTransGen_iff_eq_or_transGen.mp hr with rfl|h
  · exact le_rfl
  exact (lt h).le

theorem pos (ha : A.1 ≠ []) : 0 < rank A :=
  lt_of_le_of_lt zero_le (decrease (show trio.Rel (trio.step A 0) A from ⟨ha,0,rfl⟩))

theorem append (h : C.1 = A.1 ++ B.1) : rank C = rank A + rank B := by
  induction B using WellFounded.induction bm4_wf generalizing C with
  | h B ih =>
    by_cases hb : B.1 = []
    · rw [hb,List.append_nil] at h
      rw [empty hb,add_zero,show C = A from Subtype.ext h]
    have hc : C.1 ≠ [] := by simp [h,hb]
    rw [eqn C hc,eqn B hb,Ordinal.add_iSup]
    apply iSup_congr
    intro n
    rw [Order.succ_eq_add_one,Order.succ_eq_add_one,← add_assoc,ih (trio.step B n) ⟨hb,n,rfl⟩ (C := trio.step C n)]
    change expand C.1 n = A.1 ++ expand B.1 n
    rw [h,Blocks.step_append _ B hb]

abbrev Single := {A : trio.State // Atomic A.1}

def next (A : Single) : trio.State := ⟨A.1.1 ++ [(1,0,0)],Snoc.snoc_std A.1 A.2⟩

theorem copies (A : Single) : Copies (next A).1 A.1.1 := by
  have hc : col (next A).1 A.1.1.length = (1,0,0) := by
    rw [← Nat.add_zero A.1.1.length]; exact Blocks.col_right _ [(1,0,0)] 0
  have h := Snoc.copies (x := A.1.1.length) (M := (next A).1)
    (by simp [next]) (List.length_pos_iff.mpr A.2.1) hc (Snoc.atomic_snoc A.2)
    ((sInvX_std' (next A).2.1).resolve_left (next A).2.2).e00
  rw [show (next A).1.take A.1.1.length = A.1.1 from List.take_left] at h
  exact h

theorem step_next (A : Single) (n : Nat) :
    rank (trio.step (next A) n) = rank A.1 * n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    apply empty
    change expand (next A).1 0 = []
    rw [copies A]; rfl
  | succ n ih =>
    have he : (trio.step (next A) (n+1)).1 =
        (trio.step (next A) n).1 ++ A.1.1 := by
      change expand (next A).1 (n+1) = expand (next A).1 n ++ _
      rw [copies A,copies A,List.range_succ,List.flatMap_append]; simp
    rw [append he,ih,Nat.cast_succ,mul_add,mul_one]


theorem next_eq (A : Single) : rank (next A) = rank A.1 * ω := by
  have hn : (next A).1 ≠ [] := by simp [next]
  apply le_antisymm
  · rw [eqn _ hn]
    apply Ordinal.iSup_le
    intro n
    rw [step_next]
    exact Order.succ_le_of_lt (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (pos A.2.1))
  · rw [← iSup_natCast, Ordinal.mul_iSup]
    apply Ordinal.iSup_le
    intro n
    rw [← step_next]
    exact (decrease ⟨hn,n,rfl⟩).le

def before (A B : Single) := TransGen trio.Rel A.1 B.1

instance wf : IsWellFounded Single before := ⟨InvImage.wf Subtype.val bm4_wf.transGen⟩

noncomputable def idx (A : Single) := IsWellFounded.rank before A

theorem jump_le {A B : Single} (h : before A B) : rank (next A) ≤ rank B.1 := by
  rcases TRIO.seqlex_total B.1.1 (next A).1 with e|he|he
  · rw [show B.1 = next A from Subtype.ext e]
  · rcases Snoc.no_gap B.2 A.2.1 he with e|he'
    · have heq : B.1 = A.1 := Subtype.ext e
      have hl := lt h
      rw [heq] at hl
      exact (lt_irrefl _ hl).elim
    · exact ((lt h).not_ge (lt (Interval.reach_lex _ _ B.2.1 he')).le).elim
  · exact (lt (Interval.reach_lex _ _ (by simp [next]) he)).le


theorem lex_append {M N : Mat} (h : TRIO.seqlex M N) (P : Mat) :
    TRIO.seqlex (P ++ M) (P ++ N) := by
  induction P with
  | nil => exact h
  | cons p P ih => exact .inr ⟨rfl,ih⟩

theorem below_next {D : trio.State} (h : C.1 = A.1 ++ D.1) (ha : Atomic A.1) :
    rank C < rank (next ⟨A,ha⟩) := by
  have hn : C.1 ≠ [] := by simp [h,ha.1]
  apply lt
  apply Interval.reach_lex _ _ hn
  rw [h]
  apply lex_append (P := A.1)
  by_cases hb : D.1 = []
  · rw [hb]; simp [TRIO.seqlex]
  have hh := TRIO.stps_head ((std_stts D.2.1).resolve_left hb)
  generalize D.1 = M at hh hb ⊢
  cases M with
  | nil => contradiction
  | cons p M =>
    simp only [List.headD_cons] at hh
    subst p
    left; simp [TRIO.collt]

theorem leading (hc : C.1 ≠ []) :
    ∃ A : Single, ReflTransGen trio.Rel A.1 C ∧ rank C < rank (next A) := by
  rcases family C.2.1 C.2.2 with he|⟨A,B,ha,he,_⟩
  · contradiction
  refine ⟨⟨A,ha⟩,?_,?_⟩
  · by_cases hb : B.1 = []
    · rw [hb,List.append_nil] at he
      rw [show C = A from Subtype.ext he]
    exact (Interval.reach_lex C A ha.1 (by rw [he]; exact TRIO.seqlex_prefix hb _)).to_reflTransGen
  exact below_next he ha

/-- The exponent is the order type of the strictly smaller single-root
matrices. No judgments about the evaluator enter into this computation. -/
theorem principal (A : Single) : rank A.1 = ω ^ idx A := by
  induction A using WellFounded.induction (show WellFounded before from wf.wf) with
  | h A ih =>
    refine le_antisymm ?_ ?_
    · rw [eqn _ A.2.1]
      apply Ordinal.iSup_le
      intro n
      apply Order.succ_le_of_lt
      let C := trio.step A.1 n
      by_cases hc : C.1 = []
      · rw [empty hc]
        exact opow_pos _ omega0_pos
      obtain ⟨B,hBC,hlt⟩ := leading hc
      have hb : before B A := .tail' hBC ⟨A.2.1,n,rfl⟩
      have hi : idx B < idx A := IsWellFounded.rank_lt_of_rel (r := before) hb
      rw [next_eq,ih B hb,← opow_succ] at hlt
      exact lt_of_lt_of_le hlt (opow_le_opow_right omega0_pos (Order.succ_le_of_lt hi))
    · apply (opow_le_iff_le_log one_lt_omega0 (pos A.2.1).ne').mpr
      rw [idx,IsWellFounded.rank_eq]
      apply Ordinal.iSup_le
      rintro ⟨B,hb⟩
      apply le_log_of_opow_le one_lt_omega0
      change ω ^ Order.succ (idx B) ≤ rank A.1
      rw [opow_succ,← ih B hb,← next_eq]
      exact jump_le hb

theorem next_index (A : Single) :
    idx ⟨next A,Snoc.atomic_snoc A.2⟩ = Order.succ (idx A) := by
  apply (isNormal_opow one_lt_omega0.{0}).strictMono.injective
  change ω ^ _ = ω ^ _
  rw [← principal,opow_succ,← principal,next_eq]


theorem leading_index {D : trio.State} (h : C.1 = A.1 ++ D.1) (ha : Atomic A.1) :
    log ω (rank C) = idx ⟨A,ha⟩ := by
  have hn : C.1 ≠ [] := by simp [h,ha.1]
  have hle : rank A ≤ rank C := by
    rw [append h]
    exact le_self_add
  have ht := below_next h ha
  rw [next_eq,principal,← opow_succ] at ht
  have hp : ω ^ idx ⟨A,ha⟩ ≤ rank C := (principal ⟨A,ha⟩).symm.le.trans hle
  exact le_antisymm (Order.lt_succ_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp
    (lt_of_le_of_lt (opow_log_le_self _ (pos hn).ne') ht))) (le_log_of_opow_le one_lt_omega0 hp)

theorem atomic_iff (C : trio.State) : Atomic C.1 ↔ ∃ a : Ordinal.{0}, rank C = ω ^ a := by
  refine ⟨fun ha => ⟨_,principal ⟨C,ha⟩⟩,?_⟩
  rintro ⟨a,he⟩
  rcases family C.2.1 C.2.2 with hc|⟨A,D,ha,h,_⟩
  · exact ((opow_pos a omega0_pos).ne' (he.symm.trans (empty hc))).elim
  have hl := leading_index h ha
  rw [he,log_opow one_lt_omega0] at hl
  by_cases hd : D.1 = []
  · rw [h,hd,List.append_nil]; exact ha
  have hr := lt (Interval.reach_lex C A ha.1 (by rw [h]; exact TRIO.seqlex_prefix hd _))
  rw [he,hl,← principal] at hr
  exact (lt_irrefl _ hr).elim


theorem before_iff (A B : Single) : before A B ↔ TRIO.seqlex A.1.1 B.1.1 :=
  ⟨Snoc.smaller B.2,Interval.reach_lex _ _ A.2.1⟩

theorem index_eq (A : Single) : idx A =
    ⨆ B : {B : Single // TRIO.seqlex B.1.1 A.1.1}, Order.succ (idx B.1) := by
  unfold idx
  rw [IsWellFounded.rank_eq]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro B
    exact Ordinal.le_iSup (fun C : {C : Single // TRIO.seqlex C.1.1 A.1.1} =>
      Order.succ (idx C.1)) ⟨B.1,(before_iff _ _).mp B.2⟩
  · apply Ordinal.iSup_le
    intro B
    exact Ordinal.le_iSup (fun C : {C : Single // before C A} =>
      Order.succ (idx C.1)) ⟨B.1,(before_iff _ _).mpr B.2⟩

/-- Cantor normal form, with one power of omega per root. -/
theorem cnf (C : trio.State) :
    ∃ L : List Single, C.1 = L.flatMap (fun A => A.1.1) ∧
      L.Pairwise (fun A B => idx B ≤ idx A) ∧
      rank C = (L.map (fun A => ω ^ idx A)).sum ∧
      ∀ A ∈ L, idx A ≤ log ω (rank C) := by
  induction C using WellFounded.induction (measure (fun C : trio.State => C.1.length)).wf with
  | h C ih =>
    rcases family C.2.1 C.2.2 with he|⟨A,D,ha,he,_⟩
    · exact ⟨[],by simp [he,empty he]⟩
    obtain ⟨L,hl,hp,hr,hm⟩ := ih D (by
      change D.1.length < C.1.length
      rw [he,List.length_append]
      have := List.length_pos_iff.mpr ha.1; omega)
    have hle : rank D ≤ rank C := by rw [append he]; exact le_add_self
    have he' := leading_index he ha
    have hlt (B : Single) (hb : B ∈ L) : idx B ≤ log ω (rank C) :=
      le_trans (hm B hb) (log_mono_right _ hle)
    refine ⟨⟨A,ha⟩ :: L,?_,List.pairwise_cons.mpr ⟨fun B hb => (hlt B hb).trans he'.le,hp⟩,?_,?_⟩
    · rw [he,hl]; rfl
    · rw [append he,hr,List.map_cons,List.sum_cons,← principal]
    · intro B hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact he'.symm.le
      · exact hlt B hb

open Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)

/-- Numerical interpretation in the original googology-lean term system. -/
noncomputable def value (t : T) : Ordinal.{0} := Term.val (writeTerm t)

theorem value_lt {s t : T} (hs : isOT s = true) (ht : isOT t = true) :
    value s < value t ↔ s < t := by
  have hs' : Term.OT (writeTerm s) := (read_ot _).mp (by simpa using hs)
  have ht' : Term.OT (writeTerm t) := (read_ot _).mp (by simpa using ht)
  rw [← read_write s,← read_write t,read_lt]
  simp only [value,write_read]
  exact ⟨Term.lt_of_val_lt_OT hs' ht',Term.val_lt_val hs' ht'⟩

def Correct (A : trio.State) :=
  isOT (evaluate A.1) = true ∧ rank A = value (evaluate A.1)

theorem of_tree (h : Certified A.1) : Correct A := by
  have hr : h.cut.Inside A := .refl
  obtain ⟨a,he⟩ := h.cut.onto ⟨A,hr⟩
  have he' : (h.cut.convert a).1 = A := congrArg Subtype.val he
  have hv := h.cut.sound a
  have ht := h.cut.rank_val a
  rw [he'] at hv ht
  refine ⟨h.data.2.2.ot,?_⟩
  rw [val_unique (evaluate_val A.2.1 A.2.2) hv,value,write_read]
  exact ht

theorem step_lt (h : Correct A) (g : Correct B) (hr : trio.Rel B A) :
    evaluate B.1 < evaluate A.1 := by
  rw [← value_lt g.1 h.1,← g.2,← h.2]
  exact decrease hr

theorem covers (h : Correct A) (he : A.1 ≠ [])
    (g : ∀ n, Correct (trio.step A n)) {y : T} (hy : isOT y = true) (hl : y < evaluate A.1) :
    ∃ n, y ≤ evaluate (expand A.1 n) := by
  have hlt := (value_lt hy h.1).mpr hl
  rw [← h.2,eqn A he,Ordinal.lt_iSup_iff] at hlt
  obtain ⟨n,hn⟩ := hlt
  have hle := Order.lt_succ_iff.mp hn
  rw [(g n).2] at hle
  exact ⟨n,le_of_not_gt (fun hgt => hle.not_gt ((value_lt (g n).1 hy).mpr hgt))⟩

/-- On the full standard domain, including all sums, the pointwise rank
equations already force totality, cofinality and uniqueness of the inverse. -/
theorem complete_iff : Complete ↔ ∀ A : trio.State, Correct A := by
  constructor
  · rintro ⟨f,hf,ho,hr⟩ A
    obtain ⟨a,rfl⟩ := ho A
    have he := val_unique (evaluate_val (f a).2.1 (f a).2.2) ((hf a _).mp rfl)
    unfold Correct
    rw [he,value,write_read]
    refine ⟨(read_ot _).mpr a.2.1,?_⟩
    rw [rank,hr,Rewrite.rank_def,Term.rank_exbOT_eq_val]
  · intro h
    let U (A : trio.State) : Cut :=
      { last := A
        good := fun B _ => ⟨(h B).1,fun C hr => step_lt (h B) (h C) hr⟩
        covers := fun B _ _ hy hl => covers (h B) (Interval.not_empty hl)
          (fun n => h (trio.step B n)) hy hl }
    apply Remaining.full_inverse_iff.mpr
    intro A ha
    exact Stack.bounds (U A) (A := A) .refl (List.length_pos_iff.mp (by have := ha.1; omega))

theorem certified_of_rank (h : Earlier A) (ha : Atomic A.1)
    (ho : isOT ((valuation A.1).o 0) = true)
    (he : ω ^ idx ⟨A,ha⟩ = value ((valuation A.1).o 0)) : Certified A.1 := by
  have hr := atom (consistent A.2.1 A.2.2) ha A.2.1 A.2.2 ho
  have hv := hr.value A.2.1 A.2.2
  have hc : Correct A := ⟨hv.symm ▸ ho,(principal ⟨A,ha⟩).trans (he.trans (congrArg value hv.symm))⟩
  have hk (n : Nat) := h (trio.step A n) (.single ⟨ha.1,n,rfl⟩)
  refine .node (fun n => evaluate (expand A.1 n)) A.2.1 A.2.2 (hv.symm ▸ hr)
    (fun n _ => hk n) ?_ ?_
  · exact fun n hn => step_lt hc (of_tree (A := trio.step A n) (hk n)) ⟨hn,n,rfl⟩
  · exact fun _ hy hl => covers hc ha.1 (fun n => of_tree (hk n)) hy hl

theorem complete_of_indices
    (h : ∀ A : trio.State, Earlier A → ∀ hc : Snoc.Core A,
      isOT (Snoc.arg A.1) = true ∧ isOT ((valuation A.1).o 0) = true ∧
      ω ^ idx ⟨A,hc.1⟩ = value ((valuation A.1).o 0)) : Complete := by
  apply Snoc.complete_of_core
  intro A ih hc
  obtain ⟨ho,hr,he⟩ := h A ih hc
  have ht := certified_of_rank ih hc.1 hr he
  exact ⟨ho,hr,Stack.bounds ht.cut (A := A) .refl hc.1.1⟩



open T

theorem value_inj {s t : T} (hs : isOT s = true) (ht : isOT t = true)
    (hv : value s = value t) : s = t :=
  le_antisymm (le_of_not_gt (fun h => (value_lt ht hs).mpr h |>.ne hv.symm))
    (le_of_not_gt (fun h => (value_lt hs ht).mpr h |>.ne hv))

theorem value_le {s t : T} (hs : isOT s = true) (ht : isOT t = true) (hl : s ≤ t) :
    value s ≤ value t :=
  le_of_not_gt fun h => hl.not_gt ((value_lt ht hs).mp h)

theorem value_app (s t : T) : value (app s t) = value s + value t := by
  unfold value
  induction s with
  | z => simp [app,writeTerm]
  | psi a b c _ _ ih =>
    simp only [app,writeTerm,Term.val_cons,ih,add_assoc]

theorem head_ot {s : T} (hs : isOT s = true) : isOT (head s) = true := by
  cases s with
  | z => rfl
  | psi => exact isOT_head hs

theorem head_bound {d : Ordinal.{0}} : ∀ {s : T}, isOT s = true →
    value (head s) < ω ^ d → value s < ω ^ d
  | z,_,h => h
  | psi a b c,hs,h => by
    have hr := isOT_rest hs
    have hl : value (head c) ≤ value (head (psi a b c)) :=
      value_le (head_ot hr) (isOT_head hs) (isOT_psi_iff.mp hs).2.2.2.1
    change value (app (psi a b z) c) < _
    rw [value_app]
    exact isPrincipal_add_omega0_opow d h (head_bound hr (lt_of_le_of_lt hl h))

theorem head_eq {t : T} (ht : isOT t = true) (hn : value t ≠ 0) :
    value (head t) = ω ^ log ω (value t) := by
  apply le_antisymm
  · cases t with
    | z => exact (hn Term.val_nil).elim
    | psi a b c =>
      have hh : value (head (psi a b c)) =
          Ord.psi (value b) (value a) := by simp [head,value,writeTerm,Term.val_cons]
      have hl := value_le (head_ot ht) ht (head_le_self _)
      obtain ⟨e,he⟩ := Ord.exists_opow_of_principal (Ord.isPrincipal_add_psi (value b) (value a))
        (Ord.psi_pos _ _).ne'
      rw [hh,he] at hl ⊢
      exact opow_le_opow_right omega0_pos (le_log_of_opow_le one_lt_omega0 hl)
  · exact le_of_not_gt fun h => (opow_log_le_self ω hn).not_gt (head_bound ht h)

theorem correct_single (ha : Atomic A.1) (h : Correct A) : Ytosk.Single (evaluate A.1) := by
  have he := (principal ⟨A,ha⟩).symm.trans h.2
  have hn : value (evaluate A.1) ≠ 0 := h.2 ▸ (pos ha.1).ne'
  have hv := head_eq h.1 hn
  rw [← he,log_opow one_lt_omega0,he] at hv
  have hh := value_inj (head_ot h.1) h.1 hv
  refine ⟨h.1,?_⟩
  generalize evaluate A.1 = t at hh hn ⊢
  cases t with
  | z => exact (hn Term.val_nil).elim
  | psi a b c => exact ⟨a,b,hh.symm⟩

theorem sum_ot (ha : Atomic A.1) (h : C.1 = A.1 ++ B.1)
    (hA : Correct A) (hB : Correct B) : isOT (app (evaluate A.1) (evaluate B.1)) = true := by
  have hl : head (evaluate B.1) ≤ evaluate A.1 := by
    by_cases he : B.1 = []
    · rw [he]; exact z_le _
    have hb : rank B ≤ rank C := by rw [append h]; exact le_add_self
    have hd := (log_mono_right ω hb).trans (leading_index h ha).le
    have hv := opow_le_opow_right omega0_pos hd
    rw [hB.2,← principal,hA.2,← head_eq hB.1 (hB.2 ▸ (pos he).ne')] at hv
    exact le_of_not_gt fun hh => hv.not_gt ((value_lt hA.1 (head_ot hB.1)).mpr hh)
  apply isOT_app_of hA.1 hB.1
  obtain ⟨_,a,b,hv⟩ := correct_single ha hA
  intro q hq
  rw [hv] at hq hl
  rw [List.mem_singleton.mp hq]
  exact hl

theorem split (ha : Atomic A.1) (h : C.1 = A.1 ++ B.1)
    (hA : Correct A) (hB : Correct B) :
    Correct C ↔ evaluate C.1 = app (evaluate A.1) (evaluate B.1) := by
  have ho := sum_ot ha h hA hB
  have he : rank C = value (app (evaluate A.1) (evaluate B.1)) := by
    rw [value_app,append h,hA.2,hB.2]
  exact ⟨fun hc => value_inj hc.1 ho (hc.2.symm.trans he),fun e => by
    unfold Correct; rw [e]; exact ⟨ho,he⟩⟩


/-- At a nonempty, single-root matrix even the final fold (with all of
its zero inputs) preserves the outer form of a single psi term. -/
theorem eval_shape (A : Single) : ∃ b, evaluate A.1.1 = psi z b z := by
  let M := A.1.1
  let ρ := valuation M
  have hc : Cons M ρ := consistent A.1.2.1 A.1.2.2
  have ha : Atomic M := A.2
  have he := ha.roots_eq A.1.2.1
  obtain ⟨b,hb⟩ := shape hc ha A.1.2.1
  have hz := (mem_roots.mp (show 0 ∈ roots M by rw [he]; simp)).2
  let f := fun i => if col M i = (0,0,0) then ρ.o i else z
  have hf : ∀ n, 0 < n → n ≤ M.length → ∃ b, sumN ((List.range n).map f) = psi z b z := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro _ hn
      have step (t : T) : ∃ b, sf (psi z t z) = psi z b z := by
        obtain ⟨c,he⟩ := sp_z_form (sf t) z
        simp only [sf,he,add_z_right]; exact ⟨_,rfl⟩
      rw [List.range_succ,List.map_append,List.map_singleton]
      simp only [sumN,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change ∃ b, sf (add (sumN ((List.range n).map f)) (f n)) = psi z b z
      by_cases h : n = 0
      · subst n
        have hh : f 0 = psi z b z := by simp [f,hz,hb]
        rw [hh]
        exact step _
      have hh : f n = z := by
        have hh : col M n ≠ (0,0,0) := fun e => (ha.2 n (by omega) (by omega)).ne' (e0_of_col e)
        simp [f,hh]
      obtain ⟨d,hd⟩ := ih (by omega) (by omega)
      rw [hh,add_z_right,hd]; exact step _
  exact hf _ (List.length_pos_iff.mpr ha.1) le_rfl

theorem index_iff (A : Single) : Correct A.1 ↔ isOT (evaluate A.1.1) = true ∧
    idx A = log ω (value (evaluate A.1.1)) := by
  unfold Correct
  rw [principal A]
  refine and_congr_right fun _ => ?_
  obtain ⟨b,hb⟩ := eval_shape A
  have he : value (evaluate A.1.1) = Ord.psi (value b) 0 := by
    simp [hb,value,writeTerm,Term.val_cons]
  obtain ⟨d,hd⟩ := Ord.exists_opow_of_principal (Ord.isPrincipal_add_psi (value b) 0)
    (Ord.psi_pos _ _).ne'
  rw [he,hd,log_opow one_lt_omega0]
  exact (isNormal_opow one_lt_omega0.{0}).strictMono.injective.eq_iff

/-- Two independent tests, one for a single root and one for concatenation. -/
theorem complete_iff_index :
    Complete ↔
      (∀ A : Single, isOT (evaluate A.1.1) = true ∧
        idx A = log ω (value (evaluate A.1.1))) ∧
      (∀ A B C : trio.State, Atomic A.1 → C.1 = A.1 ++ B.1 →
        evaluate C.1 = app (evaluate A.1) (evaluate B.1)) := by
  rw [complete_iff]
  constructor
  · intro h
    exact ⟨fun A => (index_iff A).mp (h _),
      fun _ _ _ ha he => (split ha he (h _) (h _)).mp (h _)⟩
  rintro ⟨h,g⟩ C
  induction C using WellFounded.induction (measure (fun C : trio.State => C.1.length)).wf with
  | h C ih =>
    rcases family C.2.1 C.2.2 with he|⟨A,B,ha,he,_⟩
    · exact ⟨by rw [he]; rfl,by rw [empty he,he]; exact Term.val_nil.symm⟩
    have hb := ih B (by
      change B.1.length < C.1.length
      rw [he,List.length_append]
      have := List.length_pos_iff.mpr ha.1; omega)
    exact (split ha he ((index_iff ⟨A,ha⟩).mpr (h _)) hb).mpr (g A B C ha he)


/-! ## Concatenation is possible exactly up to the next single-root matrix. -/

theorem rank_lt_iff : rank A < rank B ↔ TransGen trio.Rel A B := by
  refine ⟨fun h => ?_,lt⟩
  rcases Interval.reach_total B A with e|ha|hb
  · subst A; exact (lt_irrefl _ h).elim
  · exact ha
  · exact (h.not_ge (lt hb).le).elim

theorem prepend_path (P : Mat) (h : ReflTransGen trio.Rel B C)
    (hs : Std (P ++ C.1)) (hn : P ++ C.1 ≠ SRO) :
    Std (P ++ B.1) ∧ P ++ B.1 ≠ SRO := by
  induction h with
  | refl => exact ⟨hs,hn⟩
  | @tail C D _ hr ih =>
    obtain ⟨hd,n,rfl⟩ := hr
    have h1 := Std.exp n hs
    have h2 := expand_ne_SRO hs n
    rw [Blocks.step_append P D hd n] at h1 h2
    exact ih h1 h2

theorem prepend_iff (P : Single) (B : trio.State) :
    Std (P.1.1 ++ B.1) ∧ P.1.1 ++ B.1 ≠ SRO ↔ rank B < rank (next P) := by
  constructor
  · intro hs
    let C : trio.State := ⟨_,hs⟩
    have h : C.1 = P.1.1 ++ B.1 := rfl
    exact lt_of_le_of_lt (show rank B ≤ rank C by rw [append h]; exact le_add_self)
      (below_next h P.2)
  · intro hl
    have hn : (next P).1 ≠ [] := by simp [next]
    rw [eqn _ hn,Ordinal.lt_iSup_iff] at hl
    obtain ⟨n,hn'⟩ := hl
    have hb : ReflTransGen trio.Rel B (trio.step (next P) n) := by
      rcases Interval.reach_total (trio.step (next P) n) B with e|h|h
      · rw [e]
      · exact h.to_reflTransGen
      · exact ((Order.lt_succ_iff.mp hn').not_gt (lt h)).elim
    have he : expand (next P).1 (n+1) = P.1.1 ++ (trio.step (next P) n).1 := by
      change _ = _ ++ expand (next P).1 n
      rw [copies P,copies P,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp
    have h1 := Std.exp (n+1) (next P).2.1
    have h2 := expand_ne_SRO (next P).2.1 (n+1)
    rw [he] at h1 h2
    exact prepend_path _ hb h1 h2

theorem assemble (L : List Single) (hl : L.Pairwise (fun A B => idx B ≤ idx A)) :
    ∃ C : trio.State, C.1 = L.flatMap (fun A => A.1.1) ∧
      rank C = (L.map (fun A => ω ^ idx A)).sum := by
  induction L with
  | nil =>
    let C : trio.State := ⟨[],Interval.standard (Interval.high_step 0)⟩
    exact ⟨C,rfl,empty (A := C) rfl⟩
  | cons P L ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hl
    obtain ⟨B,he,hr⟩ := ih h2
    have hlt : rank B < rank (next P) := by
      rw [hr,next_eq,principal,← opow_succ]
      suffices ∀ K : List Single, (∀ A ∈ K, idx A ≤ idx P) →
          (K.map (fun A => ω ^ idx A)).sum < ω ^ Order.succ (idx P) from this L h1
      intro K
      induction K with
      | nil => exact fun _ => opow_pos _ omega0_pos
      | cons A K ih' =>
        intro h
        rw [List.map_cons,List.sum_cons]
        exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr
          (Order.lt_succ_iff.mpr (h _ List.mem_cons_self)))
          (ih' fun a ha => h a (List.mem_cons_of_mem _ ha))
    let C : trio.State := ⟨_,(prepend_iff P B).mpr hlt⟩
    have hp : C.1 = P.1.1 ++ B.1 := rfl
    exact ⟨C,by rw [hp,he]; rfl,by rw [append hp,hr,List.map_cons,List.sum_cons,← principal]⟩


/-- A standard list of powers can be assembled into an actual certified
matrix whenever each of its entries is certified separately. -/
theorem join_correct (P : Single) (B : trio.State) (hp : Certified P.1.1)
    (hb : Certified B.1) (hl : rank B < rank (next P)) :
    ∃ C : trio.State, C.1 = P.1.1 ++ B.1 ∧
      Stack.Tree C.1 (app (evaluate P.1.1) (evaluate B.1)) ∧
      rank C = value (evaluate P.1.1) + value (evaluate B.1) := by
  let C : trio.State := ⟨_,(prepend_iff P B).mpr hl⟩
  have he : C.1 = P.1.1 ++ B.1 := rfl
  have hp' := of_tree (A := P.1) hp
  have hb' := of_tree (A := B) hb
  refine ⟨C,he,?_,by rw [append he,hp'.2,hb'.2]⟩
  apply Stack.Tree.join hp (P.2.single hp) hb _ C.2.1 C.2.2
  have ho := sum_ot P.2 he hp' hb'
  obtain ⟨_,a,b,h⟩ := P.2.single hp
  rw [h] at ho ⊢
  exact (isOT_psi_iff.mp ho).2.2.2.1

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem principal_bms (A : Single) :
    Rewrite.rank (bmsAllL_wf 2) (embed A.1) = ω ^ idx A :=
  (bm4_rank A.1).symm.trans (principal A)

theorem rank_bms_next (A : Single) :
    Rewrite.rank (bmsAllL_wf 2) (embed (next A)) =
      Rewrite.rank (bmsAllL_wf 2) (embed A.1) * ω := by
  unfold embed
  rw [← bm4_rank,← bm4_rank]
  exact next_eq A

theorem rank_bms_append (h : C.1 = A.1 ++ B.1) :
    Rewrite.rank (bmsAllL_wf 2) (embed C) =
      Rewrite.rank (bmsAllL_wf 2) (embed A) + Rewrite.rank (bmsAllL_wf 2) (embed B) := by
  unfold embed
  rw [← bm4_rank,← bm4_rank,← bm4_rank]
  exact append h

end Ytosk.Inverse.BMRank

#print axioms Ytosk.Inverse.BMRank.rank_bms_append
#print axioms Ytosk.Inverse.BMRank.rank_bms_next
#print axioms Ytosk.Inverse.BMRank.principal_bms
#print axioms Ytosk.Inverse.BMRank.index_eq
#print axioms Ytosk.Inverse.BMRank.atomic_iff
#print axioms Ytosk.Inverse.BMRank.next_index
#print axioms Ytosk.Inverse.BMRank.cnf
#print axioms Ytosk.Inverse.BMRank.assemble
#print axioms Ytosk.Inverse.BMRank.join_correct
#print axioms Ytosk.Inverse.BMRank.complete_iff
#print axioms Ytosk.Inverse.BMRank.complete_of_indices
#print axioms Ytosk.Inverse.BMRank.complete_iff_index
