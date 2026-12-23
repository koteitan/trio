import Ytosk.WfCof
import Ytosk.V3BaseI
import Ytosk.V3Total
import Googology.Goals.Basic
import Googology.Notation.ExBuchholz.RankVal
import Googology.Trans.BMS.common.TrioCofinal
import Googology.Trans.DBMS.BMS.ThreeRowLift
import Googology.Trans.ExBuchholz.BMS.Trio.TrioStd

/-!
# Inverting Ytosk.Val below SRO

The source is Googology's exbOT and the target uses Ytosk.expand with all
copy counts (zero included). No restriction to single summands or small
subscripts is imposed. The endpoint SRO has no finite value.

* read_ot and read_lt identify the two representations of a standard term.
* bm4_wf and bm4_rank use the three-row BMS proof without a descent hypothesis.
* lookup is a partial inverse by choice. inverse takes EvalCof for totality.
* goalsAll targets all three-row matrices. goals targets the standard fragment.
* goals records the seven TransGoals fields given Desc3 and EvalCof.
  rank_inverse_iff proves the converse for a rank-preserving bijection.
* Witness proves the one-step counterexample and its ranks unconditionally.
* checkTrace validates concrete Python traces without either hypothesis.
* search is an executable inverse with a finite budget. search_sound and
  search_injective are unconditional. search_total needs only EvalCof.
-/

namespace Ytosk.Inverse
open Googology Googology.Notation.ExBuchholz
open T Relation

/-! The two syntaxes, including arbitrary subscripts and tails. -/

def readTerm : Term → T
  | .nil => z
  | .cons a b c => psi (readTerm a) (readTerm b) (readTerm c)

def writeTerm : T → Term
  | z => .nil
  | psi a b c => .cons (writeTerm a) (writeTerm b) (writeTerm c)

@[simp] theorem read_write (x : T) : readTerm (writeTerm x) = x := by
  induction x <;> simp_all [readTerm, writeTerm]

@[simp] theorem write_read (x : Term) : writeTerm (readTerm x) = x := by
  induction x <;> simp_all [readTerm, writeTerm]

theorem read_inj : Function.Injective readTerm := Function.LeftInverse.injective write_read

theorem read_lt (x y : Term) : readTerm x < readTerm y ↔ x < y := by
  induction x generalizing y with
  | nil => cases y <;> simp [readTerm, Term.cmp]
  | cons a b c ia ib ic =>
    cases y with
    | nil => simp [readTerm, Term.cmp]
    | cons d e f =>
      rw [readTerm, readTerm, T.psi_lt_psi, ia, ib, ic, read_inj.eq_iff, read_inj.eq_iff]
      change _ ↔ Term.cmp _ _ = .lt
      rw [Term.cmp_cons_lt_iff, Term.cmp_eq_iff, Term.cmp_eq_iff]
      exact or_congr Iff.rfl and_or_left.symm

theorem read_le (x y : Term) : readTerm x ≤ readTerm y ↔ x ≤ y := by
  rw [Ytosk.le_iff, read_lt, read_inj.eq_iff, Term.le_iff_lt_or_eq]

/-- The two definitions enumerate components in different orders. -/
theorem mem_components (u t : Term) (x : T) :
    x ∈ comps (readTerm u) (readTerm t) ↔ ∃ y ∈ Term.G u t, readTerm y = x := by
  induction t with
  | nil => simp [readTerm, comps, Term.G]
  | cons a b c ia ib ic =>
    have he : u ≤ a ↔ ¬ lt (readTerm a) (readTerm u) = true := by
      rw [← read_le, ← Ytosk.lt_iff_lt, not_lt]
    by_cases ha : u ≤ a
    · simp [readTerm, comps, Term.G, ha, he.mp ha, ia, ib, ic, or_and_right,
        exists_or, eq_comm, or_left_comm]
    · have hl := not_not.mp (mt he.mpr ha)
      simpa [readTerm, comps, Term.G, ha, hl] using ic

theorem read_ot (x : Term) : isOT (readTerm x) = true ↔ Term.OT x := by
  induction x with
  | nil => decide
  | cons a b c ia ib ic =>
    have hh : head (readTerm c) ≤ psi (readTerm a) (readTerm b) z ↔
        Term.descHead a b c = true := by
      cases c with
      | nil => exact iff_of_true (z_le _) rfl
      | cons d e f =>
        simpa [Term.descHead, Term.head?, Term.psi, readTerm, head] using
          read_le (Term.psi d e) (Term.psi a b)
    have hg : (∀ g ∈ comps (readTerm a) (readTerm b), g < readTerm b) ↔
        (Term.G a b).all (fun y => decide (y < b)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq, mem_components]
      constructor
      · exact fun h y hy => (read_lt _ _).mp (h _ ⟨y, hy, rfl⟩)
      · rintro h _ ⟨y, hy, rfl⟩
        exact (read_lt _ _).mpr (h y hy)
    rw [readTerm, isOT_psi_iff, ia, ib, ic, hh, hg]
    unfold Term.OT
    rw [Term.isOT]
    simp only [Bool.and_eq_true]
    tauto

open Term (exbOT exbOT_wf)

/-- The graph of the inverse, without hypotheses on the evaluation. -/
def Represents (a : exbOT.State) (M : Mat) : Prop :=
  Std M ∧ Val M (readTerm a.1)

theorem represents_injective {a b : exbOT.State} {M : Mat}
    (ha : Represents a M) (hb : Represents b M) : a = b :=
  Subtype.ext (read_inj (val_unique ha.2 hb.2))

/-- Every finite term is below a sufficiently high Ω tower. -/
theorem below_tower (x : T) : ∃ n : Nat, x < tw one (n+2) := by
  induction x with
  | z => exact ⟨0, by decide⟩
  | psi a b c ia _ _ =>
    obtain ⟨n, hn⟩ := ia
    exact ⟨n+1, T.psi_lt_psi.mpr (.inl hn)⟩

theorem sro_step_val (n : Nat) :
    Val (expand SRO (n+1)) (psi z (tw one (n+2)) z) := by
  rw [expand_SRO_eq]
  let L := 1 + 3 * (n+1)
  have hl : 1 ≤ L := by unfold L; omega
  have hf : BaseFit L one := Or.inl ⟨by unfold L; omega, rfl⟩
  refine ⟨bval L one, brk L, bval_cons hf, brk_rk le_rfl, ?_⟩
  change root (Mlen L) (bval L one) = _
  rw [root_eq_roots (base_rootS hf hl) (base_rootP hf hl), Mlen_roots hl,
    List.map_singleton, sumN_single (bval_ot_o hf hl), bval_o0, if_pos (by unfold L; omega)]
  rw [show Kd L 1 + 1 = n+2 by unfold Kd L; omega]

theorem below_sro_step (a : exbOT.State) :
    ∃ n t, Val (expand SRO n) t ∧ readTerm a.1 < t := by
  have ht : readTerm a.1 < Om one := (read_lt _ _).mpr a.2.2
  cases he : readTerm a.1 with
  | z => exact ⟨1, _, sro_step_val 0, T.z_lt_psi _ _ _⟩
  | psi u v w =>
    rw [he] at ht
    have hu : u = z := lt_one_iff.mp ((lt_om_iff.mp ht).resolve_left (by simp))
    obtain ⟨n, hn⟩ := below_tower v
    exact ⟨_, _, sro_step_val n, T.psi_lt_psi.mpr (.inr (.inl ⟨hu, hn⟩))⟩

/-- BM4, with the original copy count (including zero) of Ytosk.expand. -/
def trio : Rewrite where
  State := {M : Mat // Std M ∧ M ≠ SRO}
  halted := fun M => M.1 = []
  step := fun M n => ⟨expand M.1 n, .exp n M.2.1, expand_ne_SRO M.2.1 n⟩

private theorem rank_lt_path {R : Rewrite} [IsWellFounded R.State R.Rel]
    {a b : R.State} (h : TransGen R.Rel b a) :
    IsWellFounded.rank R.Rel b < IsWellFounded.rank R.Rel a := by
  induction h with
  | single hr => exact IsWellFounded.rank_lt_of_rel hr
  | tail _ hr ih => exact lt_trans ih (IsWellFounded.rank_lt_of_rel hr)

section BMS
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem standard_bridge {M : Mat} (hm : TRIO.ST_TS M) : TrioCof.ST_TS M := by
  induction hm with
  | diag v => exact .diag v
  | oper _ hn ih => exact .oper ih hn

def asBms (M : Mat) : (bmsAllL 2).State :=
  ⟨toL M, by
    intro c hc
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
    rfl⟩

theorem expand_bridge {M : Mat} (hs : Std M) (n : Nat) :
    asBms (expand M (n+1)) = (bmsAllL 2).step (asBms M) n := by
  apply Subtype.ext
  change toL (expand M (n+1)) = expandRL 3 n (toL M)
  by_cases h : 1 < M.length
  · have hn : M ≠ [] := by intro e; simp [e] at h
    have hp := standard_bridge ((std_stts hs).resolve_left hn)
    rw [expand_eq_oper _ _ h, expandRL_toL hp h]
    rfl
  · rw [expandRL_short _ (by rw [toL_length]; omega)]
    by_cases he : M = []
    · subst M; rfl
    · have := List.length_pos_of_ne_nil he
      rw [expand_len_one (by omega)]
      rfl

theorem bms_drop {M : Mat} (hne : M ≠ []) :
    (bmsAllL 2).Rel (asBms M.dropLast) (asBms M) := by
  refine ⟨?_, 0, Subtype.ext ?_⟩
  · change M.map colL ≠ []
    simpa using hne
  · change toL M.dropLast = expandRL 3 0 (toL M)
    rw [TrioStd.expandRL_zero 3 (toL M) (asBms M).2]
    exact List.map_dropLast

theorem bms_take {M : Mat} {j : Nat} (h : j < M.length) :
    TransGen (bmsAllL 2).Rel (asBms (M.take j)) (asBms M) := by
  induction M using List.reverseRecOn with
  | nil => simp at h
  | append_singleton M a ih =>
    have hd := bms_drop (M := M ++ [a]) (by simp)
    rw [List.dropLast_concat] at hd
    simp only [List.length_append, List.length_singleton] at h
    rw [List.take_append_of_le_length (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
    · rw [e, List.take_length]
      exact .single hd
    · exact .tail (ih l) hd

theorem step_bridge {A B : trio.State} (h : trio.Rel B A) :
    TransGen (bmsAllL 2).Rel (asBms B.1) (asBms A.1) := by
  obtain ⟨hne, n, rfl⟩ := h
  change TransGen _ (asBms (expand A.1 n)) _
  cases n with
  | zero =>
    obtain ⟨j, hj, he⟩ := expand_zero_take (M := A.1) hne
    rw [he]
    exact bms_take hj
  | succ n =>
    rw [expand_bridge A.2.1 n]
    apply TransGen.single
    refine ⟨?_, n, rfl⟩
    change A.1.map colL ≠ []
    simpa using (show A.1 ≠ [] from hne)

theorem bm4_wf : trio.WF :=
  Subrelation.wf (fun {_ _} h => step_bridge h)
    (InvImage.wf (fun A : trio.State => asBms A.1) (bmsAllL_wf 2).transGen)

/-- Copy count zero adds a shortcut through prefixes. It changes no rank. -/
theorem bm4_rank (A : trio.State) : Rewrite.rank bm4_wf A =
    Rewrite.rank (bmsAllL_wf 2) (asBms A.1) := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    refine le_antisymm ?_ ?_
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨B, hb⟩
      have hlt := rank_lt_path (step_bridge hb)
      rw [← ih _ hb] at hlt
      exact Order.succ_le_of_lt hlt
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨_, hne, n, rfl⟩
      have hs : trio.Rel (trio.step A (n+1)) A := by
        refine ⟨?_, n+1, rfl⟩
        intro he
        apply hne
        change toL A.1 = []
        rw [show A.1 = [] from he]
        rfl
      have hlt := IsWellFounded.rank_lt_of_rel hs
      rw [ih _ hs] at hlt
      change IsWellFounded.rank _ (asBms (expand A.1 (n+1))) < _ at hlt
      rw [expand_bridge A.2.1] at hlt
      exact Order.succ_le_of_lt hlt

end BMS

/-- Full inverse specification, including both directions of the graph. -/
def IsInverse (f : exbOT.State → trio.State) : Prop :=
  ∀ a M, f a = M ↔ Val M.1 (readTerm a.1)

/-- Coverage needs only cofinality. Well-foundedness comes from three-row BMS. -/
theorem represents_total (hc : EvalCof) (a : exbOT.State) :
    ∃ M : trio.State, Val M.1 (readTerm a.1) := by
  obtain ⟨n, t, hv, hl⟩ := below_sro_step a
  let A : trio.State := ⟨expand SRO n, Std.exp n Std.sro, expand_ne_SRO Std.sro n⟩
  suffices ∀ B : trio.State, ∀ x, Val B.1 x → readTerm a.1 ≤ x →
      ∃ M : trio.State, Val M.1 (readTerm a.1) from this A t hv hl.le
  intro B
  induction B using WellFounded.induction bm4_wf with
  | h B ih =>
    intro x hx hle
    rcases eq_or_lt_of_le hle with e | hlt
    · exact ⟨B, e.symm ▸ hx⟩
    have he : B.1 ≠ [] := by
      intro e
      rw [e] at hx
      rw [val_unique hx val_nil] at hlt
      exact not_lt_z _ hlt
    obtain ⟨k, y, hy, hle⟩ := hc _ B.2.1 B.2.2 he _ _ hx ((read_ot _).mpr a.2.1) hlt
    exact ih (trio.step B k) ⟨he, k, rfl⟩ y hy hle

theorem value_step (hd : Desc3) {A B : trio.State} {x y : T}
    (ha : Val A.1 x) (hb : Val B.1 y) (hr : trio.Rel B A) : y < x := by
  obtain ⟨hne, n, rfl⟩ := hr
  obtain ⟨_, _, h, h', _, hl⟩ := hd _ n A.2.1 A.2.2 hne
  rwa [val_unique ha h, val_unique hb h']

theorem value_nonzero (hd : Desc3) {A : trio.State} {x : T} (hv : Val A.1 x)
    (hne : A.1 ≠ []) : z < x := by
  obtain ⟨_, _, h, _, _, hl⟩ := hd _ 0 A.2.1 A.2.2 hne
  rw [val_unique hv h]
  exact lt_of_le_of_lt (z_le _) hl

theorem value_ot (hd : Desc3) {A : trio.State} {x : T} (hv : Val A.1 x) : isOT x = true := by
  by_cases h : A.1 = []
  · rw [h] at hv
    rw [val_unique hv val_nil]
    rfl
  obtain ⟨_, _, hv', _, hot, _⟩ := hd _ 0 A.2.1 A.2.2 h
  rwa [val_unique hv hv']

theorem value_strict (hd : Desc3) {A B : trio.State} {x y : T} (ha : Val A.1 x)
    (hb : Val B.1 y) (hl : TRIO.seqlex B.1 A.1) : y < x := by
  by_cases he : B.1 = []
  · rw [he] at hb
    rw [val_unique hb val_nil]
    apply value_nonzero hd ha
    intro e
    rw [he, e] at hl
    exact seqlex_irrefl _ hl
  obtain ⟨_, _, h, h', _, _, lt⟩ := order_pres hd A.2.1 B.2.1 A.2.2 he hl
  rwa [val_unique ha h, val_unique hb h']

theorem value_unique_matrix (hd : Desc3) {A B : trio.State} {x : T}
    (ha : Val A.1 x) (hb : Val B.1 x) : A = B := by
  rcases TRIO.seqlex_total A.1 B.1 with e | l | l
  · exact Subtype.ext e
  · exact absurd (value_strict hd hb ha l) (lt_irrefl _)
  · exact absurd (value_strict hd ha hb l) (lt_irrefl _)

/-- Partial inverse with no assumptions and no arbitrary matrix for missing values. -/
noncomputable def lookup (a : exbOT.State) : Option trio.State := by
  classical
  exact if h : ∃ M : trio.State, Val M.1 (readTerm a.1) then some h.choose else none

theorem lookup_sound {a : exbOT.State} {M : trio.State} (h : lookup a = some M) :
    Val M.1 (readTerm a.1) := by
  unfold lookup at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · contradiction

theorem lookup_injective {a b : exbOT.State} {M : trio.State}
    (ha : lookup a = some M) (hb : lookup b = some M) : a = b :=
  represents_injective ⟨M.2.1, lookup_sound ha⟩ ⟨M.2.1, lookup_sound hb⟩

theorem lookup_iff (hd : Desc3) (a : exbOT.State) (M : trio.State) :
    lookup a = some M ↔ Val M.1 (readTerm a.1) := by
  refine ⟨lookup_sound, fun hv => ?_⟩
  have hex : ∃ N : trio.State, Val N.1 (readTerm a.1) := ⟨M, hv⟩
  unfold lookup
  rw [dif_pos hex, value_unique_matrix hd hex.choose_spec hv]

/-- Every standard matrix below SRO is hit, using only descent. -/
theorem lookup_onto (hd : Desc3) (M : trio.State) : ∃ a, lookup a = some M := by
  obtain ⟨t, hv⟩ := val_std M.2.1 M.2.2
  have hot := value_ot hd hv
  have hlt := val_lt_Om1 hv
  let a : exbOT.State := ⟨writeTerm t, (read_ot _).mp (by simpa using hot),
    (read_lt _ _).mp (by rw [read_write]; exact hlt)⟩
  refine ⟨a, (lookup_iff hd a M).mpr ?_⟩
  change Val _ (readTerm (writeTerm t))
  rwa [read_write]

noncomputable def inverse (hc : EvalCof) (a : exbOT.State) : trio.State :=
  (represents_total hc a).choose

theorem inverse_sound (hc : EvalCof) (a : exbOT.State) :
    Val (inverse hc a).1 (readTerm a.1) := (represents_total hc a).choose_spec

theorem inverse_injective (hc : EvalCof) : Function.Injective (inverse hc) := by
  intro a b e
  have ha := inverse_sound hc a
  rw [e] at ha
  exact Subtype.ext (read_inj (val_unique ha (inverse_sound hc b)))

theorem inverse_spec (hd : Desc3) (hc : EvalCof) : IsInverse (inverse hc) := by
  intro a M
  have h : Val (inverse hc a).1 (readTerm a.1) := (represents_total hc a).choose_spec
  exact ⟨by rintro rfl; exact h, value_unique_matrix hd h⟩

theorem inverse_lookup (hc : EvalCof) (a : exbOT.State) :
    lookup a = some (inverse hc a) := by
  unfold lookup
  rw [dif_pos (represents_total hc a)]
  rfl

namespace Witness

/-- ψ₀(Ω_ω) and ω. -/
def high : exbOT.State :=
  ⟨Term.psi .nil (Term.psi Term.tw .nil), by decide, by decide⟩

def low : exbOT.State := ⟨Term.tw, by decide, by decide⟩

def highM : trio.State :=
  ⟨[(0,0,0),(1,1,1)], by
    have h := std_take (Std.exp 1 Std.sro) 2 (by decide)
    exact h, by decide⟩

def lowM : trio.State :=
  ⟨[(0,0,0),(1,0,0)], by
    have h := std_take (Std.exp 2 highM.2.1) 2 (by decide)
    exact std_take (Std.exp 2 h) 2 (by decide), by decide⟩

theorem source : exbOT.Rel low high := by
  refine ⟨(by intro h; cases h), 0, Subtype.ext ?_⟩
  change Term.tw = Term.fs high.1 (Term.idx high.1 0)
  have e : Term.idx high.1 0 = .nil := by decide
  rw [e]
  have f : Term.fs (Term.psi Term.tw .nil) .nil = Term.t1 := by
    rw [Term.fs]
    simp [Term.dom, Term.tw, Term.t1, Term.psi, Term.fs, Term.numVal, Term.repeatPrin]
  change Term.tw = Term.fs (Term.cons .nil (Term.psi Term.tw .nil) .nil) .nil
  rw [Term.fs]
  have d : Term.dom (Term.psi Term.tw .nil) = Term.tw := by decide
  simp [d, f, Term.tw, Term.t1, Term.psi]

theorem high_val : Val highM.1 (readTerm high.1) := by
  obtain ⟨t, hv⟩ := val_std highM.2.1 highM.2.2
  obtain ⟨ρ, rk, hc, hr, _⟩ := hv
  refine ⟨ρ, rk, hc, hr, ?_⟩
  obtain ⟨h0, v0⟩ := hc 0 (by decide)
  obtain ⟨h1, v1⟩ := hc 1 (by decide)
  change ρ.v 0 = z at v0
  change ρ.v 1 = sf (add (ρ.v 0) wT) at v1
  rw [v0] at v1
  change ρ.o 1 = sf (psi (ρ.v 1) z z) at h1
  rw [v1] at h1
  change ρ.o 0 = sf (psi (ρ.v 0) (sumN [ρ.o 1]) z) at h0
  change sumN [ρ.o 0, z] = _
  rw [h0, v0, h1]
  decide +kernel

theorem low_val : Val lowM.1 (readTerm low.1) := by
  obtain ⟨t, hv⟩ := val_std lowM.2.1 lowM.2.2
  obtain ⟨ρ, rk, hc, hr, _⟩ := hv
  refine ⟨ρ, rk, hc, hr, ?_⟩
  obtain ⟨h0, v0⟩ := hc 0 (by decide)
  obtain ⟨h1, v1⟩ := hc 1 (by decide)
  change ρ.v 0 = z at v0
  change ρ.v 1 = z at v1
  change ρ.o 1 = sf (psi (ρ.v 1) z z) at h1
  change ρ.o 0 = sf (psi (ρ.v 0) (sumN [ρ.o 1]) z) at h0
  change sumN [ρ.o 0, z] = _
  rw [h0, v0, h1, v1]
  decide +kernel

theorem expand_high (n : Nat) :
    expand highM.1 n = (List.range n).map (fun j => (j,j,0)) := by
  change (List.range n).flatMap (fun j => [(0 + j * 1, 0 + j * 1, 0)]) = _
  simp
  generalize List.range n = l
  induction l <;> simp_all

theorem no_step : ¬ trio.Rel lowM highM := by
  rintro ⟨_, k, he⟩
  have h : lowM.1 = expand highM.1 k := congrArg Subtype.val he
  rw [expand_high] at h
  have hn := congrArg List.length h
  rw [List.length_map, List.length_range] at hn
  subst k
  exact absurd h (by decide)

theorem two_steps : ∃ c, trio.Rel c highM ∧ trio.Rel lowM c :=
  ⟨trio.step highM 2, ⟨(by intro h; cases h), 2, rfl⟩, ⟨(by intro h; cases h), 2, rfl⟩⟩

end Witness

/-- Any inverse of the graph fails to send every single step to a single step. -/
theorem IsInverse.not_preserves {f : exbOT.State → trio.State} (hf : IsInverse f) :
    ¬ ∀ a b, exbOT.Rel b a → trio.Rel (f b) (f a) := by
  intro h
  have hr := h _ _ Witness.source
  rw [(hf _ _).mpr Witness.low_val, (hf _ _).mpr Witness.high_val] at hr
  exact Witness.no_step hr

theorem IsInverse.injective {f : exbOT.State → trio.State} (hf : IsInverse f) :
    Function.Injective f := by
  intro a b e
  exact represents_injective ⟨(f b).2.1, (hf a _).mp e⟩ ⟨(f b).2.1, (hf b _).mp rfl⟩

theorem IsInverse.onto {f : exbOT.State → trio.State} (hf : IsInverse f) (hd : Desc3) :
    Function.Surjective f := by
  intro M
  obtain ⟨a, h⟩ := lookup_onto hd M
  exact ⟨a, (hf _ _).mpr (lookup_sound h)⟩

private theorem lift_reach {A B : trio.State} (h : TransGen Step' B.1 A.1) :
    TransGen trio.Rel B A := by
  suffices ∀ x y, TransGen Step' x y → ∀ b a : trio.State, b.1 = x → a.1 = y →
      TransGen trio.Rel b a from this _ _ h B A rfl rfl
  intro x y hr
  induction hr with
  | single h =>
    rintro b a rfl rfl
    obtain ⟨_, hne, n, he⟩ := h
    exact .single ⟨hne, n, Subtype.ext he⟩
  | tail _ h ih =>
    intro b a eb ea
    obtain ⟨_, hne, n, e⟩ := h
    subst ea
    exact .tail (ih b (trio.step a n) eb e.symm) ⟨hne, n, rfl⟩

/-- From any nonterminal matrix the empty matrix can be reached. -/
theorem reach_empty (A B : trio.State) (hne : A.1 ≠ []) (he : B.1 = []) :
    TransGen trio.Rel B A := by
  induction A using WellFounded.induction (bm4_wf) with
  | h A ih =>
    have hr : trio.Rel (trio.step A 1) A := ⟨hne, 1, rfl⟩
    by_cases hs : (trio.step A 1).1 = []
    · rw [show B = trio.step A 1 from Subtype.ext (he.trans hs.symm)]
      exact .single hr
    · exact .tail (ih _ hr hs) hr

theorem reach_iff (hd : Desc3) {A B : trio.State} {x y : T}
    (ha : Val A.1 x) (hb : Val B.1 y) : TransGen trio.Rel B A ↔ y < x := by
  constructor
  · intro h
    induction h generalizing x with
    | single hr => exact value_step hd ha hb hr
    | @tail C A _ hr ih =>
      obtain ⟨_, hc⟩ := val_std C.2.1 C.2.2
      exact lt_trans (ih hc) (value_step hd ha hc hr)
  · intro h
    by_cases he : B.1 = []
    · apply reach_empty A B _ he
      intro e
      rw [e] at ha
      rw [val_unique ha val_nil] at h
      exact not_lt_z _ h
    rcases TRIO.seqlex_total B.1 A.1 with e | hl | hl
    · rw [e] at hb
      exact absurd (val_unique hb ha) h.ne
    · exact lift_reach (reach_of_seqlex hd _ A.2.1 _ B.2.1 he hl)
    · exact absurd (value_strict hd hb ha hl) h.not_gt

theorem source_reach (a b : exbOT.State) :
    TransGen exbOT.Rel b a ↔ readTerm b.1 < readTerm a.1 := by
  rw [read_lt]
  constructor
  · intro h
    induction h with
    | single hr => exact (Term.exbOT_Rel_lt hr).2.2
    | tail _ hr ih => exact Term.lt_trans ih (Term.exbOT_Rel_lt hr).2.2
  · induction a using WellFounded.induction exbOT_wf with
    | h a ih =>
      intro hl
      have hne : a.1 ≠ .nil := by
        intro e
        rw [e] at hl
        exact not_lt_z _ ((read_lt _ _).mpr hl)
      obtain ⟨n, hn⟩ := Term.exbOT_exists_le_step a hne b.2.1 hl
      have hr : exbOT.Rel (exbOT.step a n) a := ⟨hne, n, rfl⟩
      rcases Term.le_iff_lt_or_eq.mp hn with l | e
      · exact .tail (ih _ hr l) hr
      · rw [show b = exbOT.step a n from Subtype.ext e]
        exact .single hr

theorem IsInverse.reach {f : exbOT.State → trio.State} (hf : IsInverse f) (hd : Desc3)
    (a b : exbOT.State) : TransGen trio.Rel (f b) (f a) ↔ TransGen exbOT.Rel b a :=
  (reach_iff hd ((hf a _).mp rfl) ((hf b _).mp rfl)).trans (source_reach a b).symm

theorem IsInverse.cofinal {f : exbOT.State → trio.State} (hf : IsInverse f) (hd : Desc3)
    (a : exbOT.State) (c : trio.State) (hr : trio.Rel c (f a)) :
    ∃ b, exbOT.Rel b a ∧ ReflTransGen trio.Rel c (f b) := by
  obtain ⟨d, rfl⟩ := hf.onto hd c
  have hl := value_step hd ((hf a _).mp rfl) ((hf d _).mp rfl) hr
  have hne : a.1 ≠ .nil := by
    intro he
    rw [he, readTerm] at hl
    exact not_lt_z _ hl
  obtain ⟨n, hn⟩ := Term.exbOT_exists_le_step a hne d.2.1 ((read_lt _ _).mp hl)
  refine ⟨exbOT.step a n, ⟨hne, n, rfl⟩, ?_⟩
  rcases Term.le_iff_lt_or_eq.mp hn with l | e
  · exact ((hf.reach hd _ _).mpr ((source_reach _ _).mpr
      ((read_lt _ _).mpr l))).to_reflTransGen
  · rw [show d = exbOT.step a n from Subtype.ext e]

/-- Rank is unchanged on the entire countable domain. -/
theorem IsInverse.rank {f : exbOT.State → trio.State} (hf : IsInverse f) (hd : Desc3)
    (a : exbOT.State) :
    Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  induction a using WellFounded.induction exbOT_wf with
  | h a ih =>
    refine le_antisymm ?_ ?_
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨c, hc⟩
      obtain ⟨b, hb, hbc⟩ := hf.cofinal hd a c hc
      have hle : IsWellFounded.rank trio.Rel c ≤ IsWellFounded.rank trio.Rel (f b) := by
        rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | l
        · rw [e]
        · exact (rank_lt_path l).le
      rw [ih _ hb] at hle
      exact Order.succ_le_of_lt (lt_of_le_of_lt hle (IsWellFounded.rank_lt_of_rel hb))
    · rw [IsWellFounded.rank_eq]
      refine Ordinal.iSup_le ?_
      rintro ⟨b, hb⟩
      have hlt := rank_lt_path ((hf.reach hd a b).mpr (.single hb))
      rw [ih b hb] at hlt
      exact Order.succ_le_of_lt hlt

theorem IsInverse.rank_eq_val {f : exbOT.State → trio.State} (hf : IsInverse f)
    (hd : Desc3) (a : exbOT.State) : Rewrite.rank bm4_wf (f a) = Term.val a.1 := by
  rw [hf.rank hd, Rewrite.rank_def, Term.rank_exbOT_eq_val]

/-- The seven marks use the actual definitions from Googology.Goals.Basic.
The target consists precisely of standard matrices strictly below SRO. -/
noncomputable def goals (hd : Desc3) (hc : EvalCof) :
    TransGoals (fun _ : Unit => exbOT) (fun _ => trio) (fun _ _ => True)
      (fun _ => inverse hc) where
  sourceEn := "extended Buchholz's ψ"
  sourceJa := "拡張ブーフホルツ ψ"
  targetEn := "standard BM4 trio sequences below SRO"
  targetJa := "SRO 未満の標準トリオ数列 (BM4)"
  preserves := .refuted fun h =>
    (inverse_spec hd hc).not_preserves (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply (inverse_spec hd hc).not_preserves
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ h => inverse_injective hc h
  surjective := .proved (by
    intro _ M
    obtain ⟨a, e⟩ := (inverse_spec hd hc).onto hd M
    exact ⟨a, trivial, e⟩)
  cofinal := .proved (by
    intro _ a _ c hr
    obtain ⟨b, hb, hbc⟩ := (inverse_spec hd hc).cofinal hd a c hr
    exact ⟨b, trivial, hb, hbc⟩)
  rank := .proved fun _ => ⟨exbOT_wf, bm4_wf, fun a _ => (inverse_spec hd hc).rank hd a⟩

/-- Package a countable standard Ytosk term as an exbOT state. -/
def stateOf (t : T) (hot : isOT t = true) (hlt : t < Om one) : exbOT.State :=
  ⟨writeTerm t, (read_ot _).mp (by simpa using hot),
    (read_lt _ _).mp (by rw [read_write]; exact hlt)⟩

theorem evalCof_necessary {f : exbOT.State → trio.State} (hf : IsInverse f)
    (hd : Desc3) : EvalCof := by
  intro M hs hne _ x y hx hy hl
  let a : trio.State := ⟨M, hs, hne⟩
  let b := stateOf y hy (lt_trans hl (val_lt_Om1 hx))
  have hb : Val (f b).1 y := by
    have h := (hf b _).mp rfl
    change Val _ (readTerm (writeTerm y)) at h
    rwa [read_write] at h
  have path := (reach_iff hd (A := a) hx hb).mpr hl
  obtain ⟨c, hbc, _, n, rfl⟩ := TransGen.tail'_iff.mp path
  obtain ⟨z', hv⟩ := val_std (trio.step a n).2.1 (trio.step a n).2.2
  refine ⟨n, z', hv, ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hbc with e | h
  · rw [e] at hv
    exact (val_unique hb hv).le
  · exact ((reach_iff hd hv hb).mp h).le

/-- Under descent, evaluation cofinality is equivalent to totality of lookup. -/
theorem evalCof_iff_total (hd : Desc3) :
    EvalCof ↔ ∀ a, ∃ M, lookup a = some M := by
  constructor
  · exact fun hc a => ⟨_, inverse_lookup hc a⟩
  · intro h
    choose f hf using h
    apply evalCof_necessary (f := f) _ hd
    intro a M
    rw [← lookup_iff hd, hf, Option.some.injEq]

section BMS
open Googology.Trans.BMS

/-- The larger endpoint of the failed one-step simulation has the correct rank. -/
theorem Witness.high_rank : Rewrite.rank bm4_wf Witness.highM =
    Rewrite.rank exbOT_wf Witness.high := by
  rw [bm4_rank, Rewrite.rank_def, Rewrite.rank_def, Term.rank_exbOT_eq_val]
  exact (rank_bmsAllL_of_bmsL 2 ((bmsLStd 2).gen 1)).trans
    Googology.Trans.DBMS.rank_bmsL_gen_three_one

end BMS

namespace Witness

/-- The local correspondence through ω needs neither of the two global hypotheses. -/
def num (n : Nat) : exbOT.State :=
  ⟨Term.numeral n, Term.OT_numeral n, Term.lt_trans (Term.numeral_lt_tw n) (by decide)⟩

def zeros (n : Nat) : trio.State := trio.step lowM n

theorem zeros_eq (n : Nat) : (zeros n).1 = List.replicate n (0,0,0) := by
  change (List.range n).flatMap (fun j => [(0 + j * 0, 0 + j * 0, 0)]) = _
  simp
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.replicate_succ']
    rfl

theorem zeros_take (n : Nat) :
    (zeros (n+1)).1.take ((zeros (n+1)).1.length - 1) = (zeros n).1 := by
  simp [zeros_eq]

theorem zeros_col (n : Nat) : col (zeros (n+1)).1 ((zeros (n+1)).1.length - 1) = (0,0,0) := by
  simp [zeros_eq, col, List.getD_eq_getElem?_getD]

theorem zeros_ne (n : Nat) : (zeros (n+1)).1 ≠ [] := by simp [zeros_eq]

theorem zeros_step (n k : Nat) : trio.step (zeros (n+1)) k = zeros n :=
  Subtype.ext ((expand_zero_last (zeros_ne n) (zeros_col n) k).trans (zeros_take n))

theorem low_step (n : Nat) : exbOT.step low n = num n := by
  apply Subtype.ext
  have hi : Term.idx Term.tw n = Term.numeral n := by
    rw [Term.idx, if_neg (by decide)]
  change Term.fs Term.tw (Term.idx Term.tw n) = Term.numeral n
  rw [hi, Term.fs_psi_of_one_numeral (b := Term.t1) (by decide)]
  have h : Term.fs Term.t1 .nil = .nil := by rw [Term.fs]; rfl
  rw [h]
  rfl

theorem num_step (n k : Nat) : exbOT.step (num (n+1)) k = num n := by
  suffices ∀ y, Term.fs (Term.numeral (n+1)) y = Term.numeral n from Subtype.ext (this _)
  intro y
  induction n with
  | zero => change Term.fs (Term.cons .nil .nil .nil) y = .nil; rw [Term.fs]; rfl
  | succ n ih =>
    change Term.fs (Term.cons .nil .nil (Term.cons .nil .nil (Term.numeral n))) y =
      Term.cons .nil .nil (Term.numeral n)
    rw [Term.fs]
    exact congrArg (Term.cons .nil .nil) ih

theorem read_num (n : Nat) : readTerm (num n).1 = natT n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (psi z z) ih

theorem zeros_val (n : Nat) : Val (zeros n).1 (readTerm (num n).1) := by
  rw [read_num]
  induction n with
  | zero => exact val_nil
  | succ n ih =>
    obtain ⟨x, hx⟩ := val_std (zeros (n+1)).2.1 (zeros (n+1)).2.2
    have hv : Val ((zeros (n+1)).1.take ((zeros (n+1)).1.length - 1)) (natT n) := by
      rwa [zeros_take]
    have he := val_zero_last (zeros_ne n) (zeros_col n) hx hv (isOT_natT n)
    have hs : ∀ k, app (natT k) one = natT (k+1) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ik => exact congrArg (psi z z) ik
    rwa [← hs, ← he]

theorem num_rank (n : Nat) :
    Rewrite.rank bm4_wf (zeros n) = Rewrite.rank exbOT_wf (num n) := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def]
  induction n with
  | zero =>
    rw [Rewrite.rank_halted (R := trio) (a := zeros 0) rfl,
      Rewrite.rank_halted (R := exbOT) (a := num 0) rfl]
  | succ n ih =>
    rw [Rewrite.rank_succ_of_const_step (zeros_ne n) (zeros_step n),
      Rewrite.rank_succ_of_const_step (by intro h; cases h) (num_step n), ih]

theorem low_rank : Rewrite.rank bm4_wf lowM = Rewrite.rank exbOT_wf low := by
  letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
  rw [Rewrite.rank_def, Rewrite.rank_def,
    Rewrite.rank_eq_iSup_nat (R := trio) (a := lowM) (by intro h; cases h),
    Rewrite.rank_eq_iSup_nat (R := exbOT) (a := low) (by intro h; cases h)]
  apply iSup_congr
  intro n
  rw [low_step]
  exact congrArg Order.succ (num_rank n)

end Witness

/-- Descent and cofinality are jointly necessary as well as sufficient.
The converse uses the rank equation to recover descent, then obtains
evaluation cofinality from the inverse. -/
theorem rank_inverse_iff :
    (∃ f : exbOT.State → trio.State, IsInverse f ∧ Function.Surjective f ∧
      ∀ a, Rewrite.rank bm4_wf (f a) = Rewrite.rank exbOT_wf a) ↔ Desc3 ∧ EvalCof := by
  constructor
  · rintro ⟨f, hf, ho, hr⟩
    letI : IsWellFounded trio.State trio.Rel := ⟨bm4_wf⟩
    have hd : Desc3 := by
      intro M n hs hS hne
      let A : trio.State := ⟨M, hs, hS⟩
      obtain ⟨a, ea⟩ := ho A
      obtain ⟨b, eb⟩ := ho (trio.step A n)
      refine ⟨_, _, (hf a A).mp ea, (hf b (trio.step A n)).mp eb,
        (read_ot _).mpr a.2.1, (read_lt _ _).mpr ?_⟩
      have hs' : trio.Rel (f b) (f a) := by rw [ea, eb]; exact ⟨hne, n, rfl⟩
      have hl : Rewrite.rank bm4_wf (f b) < Rewrite.rank bm4_wf (f a) :=
        IsWellFounded.rank_lt_of_rel hs'
      rw [hr, hr, Rewrite.rank_def, Rewrite.rank_def, Term.rank_exbOT_eq_val,
        Term.rank_exbOT_eq_val] at hl
      exact Term.lt_of_val_lt_OT b.2.1 a.2.1 hl
    exact ⟨hd, evalCof_necessary hf hd⟩
  · rintro ⟨hd, hc⟩
    have hf := inverse_spec hd hc
    exact ⟨inverse hc, hf, hf.onto hd, hf.rank hd⟩

/-! ## Certificates for the Python converter -/

/-- Each pair is a copy count and a prefix length, as in ebp2bms --trace. -/
def replay (path : List (Nat × Nat)) : Mat :=
  path.foldl (fun M p => (expand M p.1).take p.2) SRO

theorem replay_std (path : List (Nat × Nat)) : Std (replay path) := by
  induction path using List.reverseRecOn with
  | nil => exact Std.sro
  | append_singleton l p ih =>
    unfold replay
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change Std ((expand (replay l) p.1).take p.2)
    have hs := Std.exp p.1 ih
    by_cases h : p.2 ≤ (expand (replay l) p.1).length
    · exact std_take hs _ h
    · rwa [List.take_of_length_le (by omega)]

theorem replay_complete {M : Mat} (hs : Std M) : ∃ path, replay path = M := by
  induction hs with
  | sro => exact ⟨[], rfl⟩
  | @exp M n _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p ++ [(n, (expand M n).length)], ?_⟩
    unfold replay at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hp, List.take_length]

/-- Count the listed ranks strictly below x. Ties are harmless. -/
private def below (l : List Nat) (x : Nat) := (l.filter (· < x)).length

private theorem below_strict {x y : Nat} (h : x < y) (l : List Nat) :
    below l x ≤ below l y ∧ (x ∈ l → below l x < below l y) := by
  induction l with
  | nil => simp [below]
  | cons a l ih =>
    by_cases ha : a < x
    · have he : x ≠ a := by omega
      simp [below, ha, Nat.lt_trans ha h, he] at *
      exact ih
    · by_cases hb : a < y
      · simp [below, ha, hb] at *
        omega
      · have he : x ≠ a := by omega
        simpa [below, ha, hb, he] using ih

/-- The 2 * length calls of the evaluator suffice as a bound, independently
of the numbers used by the existence proof for a dependency ranking. -/
theorem compress_rank {M : Mat} {r : Bool → Nat → Nat} (hr : Rk M r) :
    ∃ q, Rk M q ∧ ∀ i, i < M.length → ∀ b, q b i < 2 * M.length := by
  let l := ((List.range M.length).map (r true)) ++ ((List.range M.length).map (r false))
  have hm (b : Bool) (i : Nat) (hi : i < M.length) : r b i ∈ l := by
    have h := List.mem_map_of_mem (f := r b) (List.mem_range.mpr hi)
    cases b
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  refine ⟨fun b i => below l (r b i), ?_, ?_⟩
  · intro i hi
    obtain ⟨hvo, hc, hv⟩ := hr i hi
    refine ⟨(below_strict hvo l).2 (hm _ i hi), ?_, ?_⟩
    · intro c h he hu
      exact (below_strict (hc c h he hu) l).2 (hm _ _ (mem_children h).2)
    · intro he
      obtain ⟨hp, hu, hb⟩ := hv he
      refine ⟨?_, ?_, ?_⟩
      · intro m h
        exact (below_strict (hp m h) l).2 (hm _ m (Nat.lt_trans (par_lt _ _ _ _ h) hi))
      · intro h k e
        exact (below_strict (hu h k e) l).2 (hm _ k (upg_lt hi e))
      · intro h j hj he k hk
        exact (below_strict (hb h j hj he k hk) l).2 (hm _ k (mem_children hk).2)
  · intro i hi b
    have hl : l.length = 2 * M.length := by simp [l, two_mul]
    refine lt_of_lt_of_le ((below_strict (Nat.lt_succ_self _) l).2 (hm b i hi)) ?_
    rw [← hl]
    exact List.length_filter_le _ _

/-- A total function with the specified value on every standard matrix below SRO. -/
def evaluate (M : Mat) : T := root M (rhsIt M (2 * M.length))

theorem evaluate_val {M : Mat} (hs : Std M) (hne : M ≠ SRO) : Val M (evaluate M) := by
  obtain ⟨r, hr⟩ := rk_std hs hne
  obtain ⟨q, hq, hlt⟩ := compress_rank hr
  refine ⟨rhsIt M (2 * M.length), q, ?_, hq, rfl⟩
  intro i hi
  have ht := iter_stable hq (2 * M.length) i hi 1
  exact ⟨(ht.1 (hlt i hi true)).symm, (ht.2 (hlt i hi false)).symm⟩

/-- Check the output matrix, its trace and its term independently. -/
def checkTrace (path : List (Nat × Nat)) (M : Mat) (t : T) : Bool :=
  decide (replay path = M) && decide (M ≠ SRO) && decide (evaluate M = t)

theorem checkTrace_sound {path : List (Nat × Nat)} {M : Mat} {t : T}
    (h : checkTrace path M t = true) : Std M ∧ Val M t := by
  simp only [checkTrace, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨e, hS⟩, rfl⟩ := h
  have hs : Std M := e ▸ replay_std path
  exact ⟨hs, evaluate_val hs hS⟩

theorem checkTrace_iff (M : Mat) (t : T) :
    (∃ path, checkTrace path M t = true) ↔ Std M ∧ Val M t := by
  constructor
  · rintro ⟨_, h⟩
    exact checkTrace_sound h
  · rintro ⟨hs, hv⟩
    have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hv
    obtain ⟨p, hp⟩ := replay_complete hs
    exact ⟨p, by simp [checkTrace, hp, hn, val_unique (evaluate_val hs hn) hv]⟩

/-- Concrete certificates need no assumption on the behavior of other matrices. -/
theorem certified {a : exbOT.State} {M : Mat} (path : List (Nat × Nat))
    (h : checkTrace path M (readTerm a.1) = true) : Represents a M :=
  checkTrace_sound h

example : Represents Witness.low [(0,0,0), (1,0,0)] :=
  certified [(1,2), (2,2), (2,2)] (by decide +kernel)

example : Represents Witness.high [(0,0,0), (1,1,1)] :=
  certified [(1,2)] (by decide +kernel)

example : checkTrace [(1,2)] [(0,0,0),(1,1,1)] wT = false := by decide +kernel

/-! ## Executable inverse by bounded search

At M, take the first expansion whose evaluation is at least the target.
The bound controls both the number of steps and the number of brackets
examined at each step. The starting point SRO is never evaluated.
-/

def nextIndex (t : T) (M : Mat) (limit : Nat) : Option Nat :=
  (List.range limit).find? fun n => decide (t ≤ evaluate (expand M n))

def searchFrom (t : T) (M : Mat) : Nat → Option Mat
  | 0 => none
  | k+1 =>
    if M ≠ SRO ∧ evaluate M = t then some M
    else match nextIndex t M (k+1) with
      | none => none
      | some n => searchFrom t (expand M n) k

def search (a : exbOT.State) (k : Nat) : Option Mat := searchFrom (readTerm a.1) SRO k

theorem searchFrom_sound {t : T} {M N : Mat} {k : Nat} (hs : Std M)
    (h : searchFrom t M k = some N) : Std N ∧ Val N t := by
  induction k generalizing M with
  | zero => contradiction
  | succ k ih =>
    rw [searchFrom] at h
    split at h
    · rename_i ht
      cases h
      exact ⟨hs, ht.2 ▸ evaluate_val hs ht.1⟩
    · split at h
      · contradiction
      · exact ih (.exp _ hs) h

theorem search_sound {a : exbOT.State} {M : Mat} {k : Nat} (h : search a k = some M) :
    Represents a M := searchFrom_sound Std.sro h

theorem search_injective {a b : exbOT.State} {M : Mat} {k l : Nat}
    (ha : search a k = some M) (hb : search b l = some M) : a = b :=
  represents_injective (search_sound ha) (search_sound hb)

private theorem nextIndex_stable {M : Mat} {t : T} {n : Nat}
    (h : t ≤ evaluate (expand M n)) :
    ∃ i, t ≤ evaluate (expand M i) ∧ ∀ k, n < k → nextIndex t M k = some i := by
  have he : nextIndex t M (n+1) ≠ none := by
    intro e
    exact List.find?_eq_none.mp e n (List.mem_range.mpr (Nat.lt_succ_self n)) (decide_eq_true h)
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp he
  have ht := List.find?_some (p := fun j => decide (t ≤ evaluate (expand M j))) hi
  refine ⟨i, of_decide_eq_true ht, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold nextIndex at *
  rw [List.range_add, List.find?_append, hi]
  rfl

/-- Once a run succeeds, increasing its budget does not change its result. -/
theorem searchFrom_mono {t : T} {M N : Mat} {k : Nat}
    (h : searchFrom t M k = some N) (d : Nat) : searchFrom t M (k+d) = some N := by
  induction k generalizing M with
  | zero => contradiction
  | succ k ih =>
    rw [Nat.succ_add, searchFrom]
    rw [searchFrom] at h
    split
    · rename_i he
      rwa [if_pos he] at h
    · rename_i he
      rw [if_neg he] at h
      cases hn : nextIndex t M (k+1) with
      | none => simp [hn] at h
      | some n =>
        have hn' : nextIndex t M (k+d+1) = some n := by
          unfold nextIndex at *
          rw [show k+d+1 = (k+1)+d by omega, List.range_add, List.find?_append, hn]
          rfl
        rw [hn']
        simp only [hn] at h
        exact ih h

private theorem search_lift {t : T} {M : Mat} {n : Nat}
    (he : ¬ (M ≠ SRO ∧ evaluate M = t)) (hn : t ≤ evaluate (expand M n))
    (ih : ∀ i, t ≤ evaluate (expand M i) → ∃ N k, searchFrom t (expand M i) k = some N) :
    ∃ N k, searchFrom t M k = some N := by
  obtain ⟨i, hi, hstable⟩ := nextIndex_stable hn
  obtain ⟨N, k, hk⟩ := ih i hi
  refine ⟨N, k+n+1, ?_⟩
  rw [searchFrom, if_neg he, hstable _ (by omega)]
  exact searchFrom_mono hk n

theorem search_below (hc : EvalCof) (t : T) (hot : isOT t = true) (A : trio.State)
    (hl : t ≤ evaluate A.1) : ∃ N k, searchFrom t A.1 k = some N := by
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    have hv := evaluate_val A.2.1 A.2.2
    rcases eq_or_lt_of_le hl with e | hlt
    · exact ⟨A.1, 1, by rw [searchFrom, if_pos ⟨A.2.2, e.symm⟩]⟩
    have hne : A.1 ≠ [] := by
      intro he
      rw [he] at hlt
      exact not_lt_z _ hlt
    obtain ⟨n, y, hy, hn⟩ := hc _ A.2.1 A.2.2 hne _ _ hv hot hlt
    rw [val_unique hy (evaluate_val (Std.exp n A.2.1) (expand_ne_SRO A.2.1 n))] at hn
    exact search_lift (fun h => hlt.ne h.2.symm) hn
      (fun i => ih (trio.step A i) ⟨hne, i, rfl⟩)

/-- For every countable standard term, a finite search budget succeeds
under EvalCof alone. Descent of the values is not needed. -/
theorem search_total (hc : EvalCof) (a : exbOT.State) : ∃ M k, search a k = some M := by
  obtain ⟨n, _, hv, hl⟩ := below_sro_step a
  rw [val_unique hv (evaluate_val (.exp n .sro) (expand_ne_SRO .sro n))] at hl
  exact search_lift (fun h => h.1 rfl) hl.le (fun i =>
    search_below hc _ ((read_ot _).mpr a.2.1) ⟨_, .exp i .sro, expand_ne_SRO .sro i⟩)

/-- The executable and the abstract inverse agree on every success. -/
theorem search_eq_inverse (hd : Desc3) (hc : EvalCof) {a : exbOT.State} {M : Mat} {k : Nat}
    (h : search a k = some M) : (inverse hc a).1 = M := by
  have hm := search_sound h
  have hn : M ≠ SRO := by
    rintro rfl
    exact not_val_SRO _ hm.2
  exact congrArg Subtype.val ((inverse_spec hd hc a ⟨M, hm.1, hn⟩).mpr hm.2)

#guard search Witness.low 10 == some [(0,0,0),(1,0,0)]
#guard search Witness.high 4 == some [(0,0,0),(1,1,1)]

theorem search_eventually (hd : Desc3) (hc : EvalCof) (a : exbOT.State) :
    ∃ k, ∀ l ≥ k, search a l = some (inverse hc a).1 := by
  obtain ⟨M, k, h⟩ := search_total hc a
  refine ⟨k, fun l hl => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [search_eq_inverse hd hc h]
  exact searchFrom_mono h d

theorem search_total_iff (hd : Desc3) :
    (∀ a, ∃ M k, search a k = some M) ↔ EvalCof := by
  refine ⟨fun h => (evalCof_iff_total hd).mpr ?_, search_total⟩
  intro a
  obtain ⟨M, _, hm⟩ := h a
  have hs := search_sound hm
  have hn : M ≠ SRO := by
    rintro rfl
    exact not_val_SRO _ hs.2
  exact ⟨⟨M, hs.1, hn⟩, (lookup_iff hd _ _).mpr hs.2⟩

/-! ## The original target of Googology.Goals.exbToTrioGoals -/

section BMS
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

def embed (M : trio.State) : (bmsAllL 2).State := asBms M.1

theorem embed_injective : Function.Injective embed :=
  fun _ _ h => Subtype.ext (toL_injective (congrArg Subtype.val h))

/-- Even the boundary is missed in the raw target. -/
theorem embed_ne_sro (M : trio.State) : embed M ≠ asBms SRO :=
  fun h => M.2.2 (toL_injective (congrArg Subtype.val h))

theorem reflect_step {A B : trio.State} (h : (bmsAllL 2).Rel (embed B) (embed A)) :
    trio.Rel B A := by
  obtain ⟨hne, n, hn⟩ := h
  have hstep : embed B = embed (trio.step A (n+1)) :=
    hn.trans (expand_bridge A.2.1 n).symm
  refine ⟨?_, n+1, embed_injective hstep⟩
  change A.1 ≠ []
  intro he
  apply hne
  change toL A.1 = []
  rw [he]
  rfl

theorem embed_reach {A B : trio.State} (h : ReflTransGen trio.Rel B A) :
    ReflTransGen (bmsAllL 2).Rel (embed B) (embed A) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (step_bridge hs).to_reflTransGen

noncomputable def toBms (hc : EvalCof) (a : exbOT.State) : (bmsAllL 2).State :=
  embed (inverse hc a)

theorem raw_not_preserves (hd : Desc3) (hc : EvalCof) :
    ¬ ∀ a b, exbOT.Rel b a → (bmsAllL 2).Rel (toBms hc b) (toBms hc a) :=
  fun h => (inverse_spec hd hc).not_preserves (fun a b hr => reflect_step (h a b hr))

theorem raw_image (hd : Desc3) (hc : EvalCof) (M : Mat) :
    (∃ a, toBms hc a = asBms M) ↔ Std M ∧ M ≠ SRO := by
  constructor
  · rintro ⟨a, ha⟩
    have he : (inverse hc a).1 = M := toL_injective (congrArg Subtype.val ha)
    rw [← he]
    exact (inverse hc a).2
  · intro h
    obtain ⟨a, ha⟩ := (inverse_spec hd hc).onto hd ⟨M, h⟩
    exact ⟨a, congrArg embed ha⟩

/-- Same source and target rewrites as exbToTrioGoals, with the full
countable source domain and the inverse of Ytosk.Val. -/
noncomputable def goalsAll (hd : Desc3) (hc : EvalCof) :
    TransGoals (fun _ : Unit => exbOT) (fun _ => bmsAllL 2) (fun _ _ => True)
      (fun _ => toBms hc) where
  sourceEn := (goals hd hc).sourceEn
  sourceJa := (goals hd hc).sourceJa
  targetEn := "all three-row matrices"
  targetJa := "全ての3行行列"
  preserves := .refuted fun h => raw_not_preserves hd hc (fun a b => h () a b trivial trivial)
  commutes := .refuted (by
    rintro ⟨ρ, h⟩
    apply raw_not_preserves hd hc
    rintro a _ ⟨hne, k, rfl⟩
    exact ⟨fun he => hne ((h ()).2 a trivial he), ρ () k, ((h ()).1 a k trivial).2⟩)
  injective := .proved fun _ _ _ _ _ e => inverse_injective hc (embed_injective e)
  surjective := .refuted (by
    intro h
    obtain ⟨a, _, he⟩ := h () (asBms SRO)
    exact embed_ne_sro (inverse hc a) he)
  cofinal := .proved (by
    rintro _ a _ _ ⟨hne, n, rfl⟩
    let C := trio.step (inverse hc a) (n+1)
    have he : embed C = (bmsAllL 2).step (toBms hc a) n :=
      expand_bridge (inverse hc a).2.1 n
    have hs : trio.Rel C (inverse hc a) := reflect_step ⟨hne, n, he⟩
    obtain ⟨b, hb, hr⟩ := (inverse_spec hd hc).cofinal hd a C hs
    rw [← he]
    exact ⟨b, trivial, hb, embed_reach hr⟩)
  rank := .proved fun _ => ⟨exbOT_wf, bmsAllL_wf 2, fun a _ =>
    (bm4_rank (inverse hc a)).symm.trans ((inverse_spec hd hc).rank hd a)⟩

end BMS

#print axioms goalsAll
#print axioms raw_image
#print axioms read_ot
#print axioms below_sro_step
#print axioms bm4_wf
#print axioms bm4_rank
#print axioms lookup_injective
#print axioms lookup_onto
#print axioms represents_total
#print axioms inverse_spec
#print axioms IsInverse.reach
#print axioms Witness.high_val
#print axioms Witness.low_val
#print axioms Witness.no_step
#print axioms Witness.two_steps
#print axioms Witness.high_rank
#print axioms Witness.low_rank
#print axioms Witness.zeros_val
#print axioms Witness.num_rank
#print axioms goals
#print axioms evalCof_iff_total
#print axioms rank_inverse_iff
#print axioms checkTrace_iff
#print axioms evaluate_val
#print axioms certified
#print axioms search_eventually
#print axioms search_sound
#print axioms search_injective
#print axioms search_total
#print axioms search_total_iff

end Ytosk.Inverse
