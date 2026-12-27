import Inverse.Common

/-! # Bounded Lean search starting at the original SRO -/
namespace Ytosk.Inverse.Search
open T Relation Forest Witness
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)

variable {M N : Mat} {t : T} {n : Nat}

def Succeeds (t : T) (N M : Mat) := ∃ k, searchFrom t M k = some N

theorem raise (he : ¬ (M ≠ SRO ∧ evaluate M = t)) (hn : t ≤ evaluate (expand M n))
    (ih : ∀ i, i ≤ n → t ≤ evaluate (expand M i) → Succeeds t N (expand M i)) :
    Succeeds t N M := by
  have h : nextIndex t M (n+1) ≠ none := by
    intro e
    exact List.find?_eq_none.mp e n (List.mem_range.mpr (Nat.lt_succ_self n)) (decide_eq_true hn)
  obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
  have hl := List.mem_range.mp (List.mem_of_find?_eq_some hi)
  have ht := of_decide_eq_true (List.find?_some (p := fun j => decide (t ≤ evaluate (expand M j))) hi)
  obtain ⟨k,hk⟩ := ih i (by omega) ht
  have hh : nextIndex t M (n+1+k) = some i := by
    unfold nextIndex at *
    rw [List.range_add,List.find?_append,hi]; rfl
  refine ⟨n+k+1,?_⟩
  rw [show n+1+k = n+k+1 by omega] at hh
  rw [searchFrom,if_neg he,hh,Nat.add_comm n k]
  exact searchFrom_mono hk n

variable (U : Cut) (a : U.terms.State)

theorem inside (A : trio.State) (ha : U.Inside A) (hl : readTerm a.1.1 ≤ evaluate A.1) :
    Succeeds (readTerm a.1.1) (U.convert a).1.1 A.1 := by
  induction A using WellFounded.induction bm4_wf with
  | h A ih =>
    rcases eq_or_lt_of_le hl with e|hl
    · have hv := evaluate_val A.2.1 A.2.2
      rw [← e] at hv
      have he := U.unique ha (U.convert a).2 hv (U.sound a)
      exact ⟨1,by rw [searchFrom,if_pos ⟨A.2.2,e.symm⟩,he]⟩
    obtain ⟨n,hn⟩ := U.covers _ ha _ ((read_ot _).mpr a.1.2.1) hl
    apply raise (fun h => hl.ne h.2.symm) hn
    intro i _ ht
    have hr : trio.Rel (trio.step A i) A := ⟨Interval.not_empty hl,i,rfl⟩
    exact ih _ hr (U.down ha hr) ht

local instance (p q : Nat × Nat × Nat) : Decidable (TRIO.collt p q) := by
  unfold TRIO.collt; infer_instance

def lex : Mat → Mat → Bool
  | [],N => decide (N ≠ [])
  | _ :: _,[] => false
  | p :: M,q :: N => decide (TRIO.collt p q) || (decide (p = q) && lex M N)

theorem lex_iff : ∀ {M N : Mat}, lex M N = true ↔ TRIO.seqlex M N
  | [],_ => by simp [lex]
  | _ :: _,[] => by simp [lex]
  | _ :: M,_ :: N => by simp [lex,lex_iff (M := M) (N := N)]

/-- A finite list of copy counts leading to an endpoint. At each stage
all smaller counts enter the certified interval. -/
def route (L : Mat) (b : T) : Mat → List Nat → Bool
  | M,[] => decide (M = L)
  | M,n :: ns =>
    (decide (M = SRO) || decide (b < evaluate M)) &&
    (List.range n).all (fun i => !lex L (expand M i)) && route L b (expand M n) ns

theorem traverse (hu : U.Inside highM) {ns : List Nat} (hs : Std M)
    (hc : route U.last.1 (evaluate U.last.1) M ns = true) :
    (M = SRO ∨ evaluate U.last.1 ≤ evaluate M) ∧
      Succeeds (readTerm a.1.1) (U.convert a).1.1 M := by
  induction ns generalizing M with
  | nil =>
    simp [route] at hc
    subst M
    exact ⟨.inr le_rfl,U.search_total a⟩
  | cons n ns ih =>
    simp only [route,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨hm,hl⟩,hc⟩ := hc
    obtain ⟨hh,ht⟩ := ih (.exp n hs) hc
    have hn := hh.resolve_left (expand_ne_SRO hs n)
    refine ⟨hm.imp_right (fun h => h.le),raise ?_ (le_trans a.2 hn) ?_⟩
    · rintro ⟨h,e⟩
      exact (lt_of_le_of_lt a.2 (hm.resolve_left h)).ne e.symm
    intro i hi he
    rcases hi.eq_or_lt with rfl|hi
    · exact ht
    let B : trio.State := ⟨_,.exp i hs,expand_ne_SRO hs i⟩
    apply inside U a B _ he
    apply (U.inside_iff hu B).mpr
    intro h
    have ht := hl i hi
    have hh : lex U.last.1 (expand M i) = true := lex_iff.mpr h
    simp [hh] at ht

def path := [1,1,2,1,2,1,2,2,2,2,2,1,2,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem checked : route Powers.summit Powers.ceiling SRO path = true := by decide


theorem succeeds (x : Powers.segment.terms.State) :
    ∃ k, search x.1 k = some (Powers.segment.convert x).1.1 := by
  have hc : route Powers.segment.last.1 (evaluate Powers.segment.last.1) SRO path = true := by
    change route Powers.summit (evaluate Powers.summit) _ _ = true
    rw [Powers.summit_tree.eval]; exact checked
  exact (traverse Powers.segment x Powers.contains_high .sro hc).2

theorem stable {a : exbOT.State} {B : Mat} {i j : Nat} (h : search a i = some M)
    (g : search a j = some B) : M = B := by
  have h1 := searchFrom_mono h j
  have h2 := searchFrom_mono g i
  rw [Nat.add_comm] at h2
  exact Option.some.inj (h1.symm.trans h2)

theorem agrees {a : exbOT.State} (ha : readTerm a.1 ≤ Powers.ceiling) :
    ∃ k, ∀ l ≥ k, search a l = some (Common.convert a).1 := by
  let x : Powers.segment.terms.State := ⟨a,(Powers.domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Common.convert a = (Powers.segment.convert x).1 :=
    (Common.agrees_with_cut Powers.segment (Powers.segment.run_spec x)).2
  refine ⟨k,fun l hl => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [he]
  exact searchFrom_mono hk d

theorem rank {a : exbOT.State} {k : Nat} (ha : readTerm a.1 ≤ Powers.ceiling)
    (h : search a k = some M) :
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a.1 := by
  obtain ⟨n,hn⟩ := agrees ha
  rw [stable h (hn n le_rfl),← bm4_rank]
  exact Common.rank_convert (Common.agrees_below a ha).1

theorem run_iff {a : exbOT.State} (ha : readTerm a.1 ≤ Powers.ceiling) :
    (∃ k, search a k = some M) ↔ Powers.segment.run? a.1 = some M := by
  let x : Powers.segment.terms.State := ⟨a,(Powers.domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Powers.segment.run? a.1 = some (Powers.segment.convert x).1.1 := Powers.segment.run_spec x
  rw [he,Option.some.injEq]
  exact ⟨fun ⟨_,h⟩ => stable hk h,fun h => ⟨k,h ▸ hk⟩⟩

theorem tw_mono : StrictMono (tw one) := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero => decide
  | succ i ih => exact psi_lt_psi.mpr (.inl ih)

theorem base_lt (n : Nat) : evaluate (expand SRO n) < evaluate (expand SRO (n+1)) := by
  have he (i : Nat) : evaluate (expand SRO (i+1)) = psi z (tw one (i+2)) z :=
    val_unique (evaluate_val (.exp _ .sro) (expand_ne_SRO .sro _)) (sro_step_val i)
  rw [he]
  cases n with
  | zero => decide
  | succ n =>
    rw [he]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,tw_mono (by omega)⟩))

theorem marker (n : Nat) :
    search (Common.marker n) (n+2) = some (expand SRO (n+1)) := by
  let t := readTerm (Common.marker n).1
  have he : evaluate (expand SRO (n+1)) = t := val_unique
    (evaluate_val (.exp _ .sro) (expand_ne_SRO .sro _)) (Common.marker_val n)
  have hl : StrictMono (fun i => evaluate (expand SRO i)) := strictMono_nat_of_lt_succ base_lt
  have hh : nextIndex t SRO (n+1) = none := by
    apply List.find?_eq_none.mpr
    intro i hi
    have h : evaluate (expand SRO i) < t := he ▸ hl (List.mem_range.mp hi)
    exact fun e => h.not_ge (of_decide_eq_true e)
  have hn : nextIndex t SRO (n+2) = some (n+1) := by
    unfold nextIndex at *
    rw [List.range_succ,List.find?_append,hh]
    simp [he]
  change searchFrom t SRO (n+2) = _
  rw [searchFrom,if_neg (fun h => h.1 rfl),hn]
  simp only
  rw [searchFrom,if_pos ⟨expand_ne_SRO .sro _,he⟩]


/-- Search success at each of the right ranks forces even surjectivity
onto all standard matrices. The direct SRO searches bound the height. -/
theorem complete_iff : Complete ↔ ∀ a : exbOT.State,
    ∃ k, search a k = some (Common.convert a).1 := by
  constructor
  · intro h a
    have hh := Remaining.full_inverse_iff.mp h
    obtain ⟨M,k,hk⟩ := search_total (Remaining.cofinality hh) a
    have hs := search_sound hk
    have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
    have he := (Common.inverse_iff.mpr h a ⟨M,hs.1,hn⟩).mpr hs.2
    exact ⟨k,by rw [he]; exact hk⟩
  intro h
  have hg : Common.Agreement := Common.sound_iff.mp fun a => (search_sound (h a).choose_spec).2
  apply Common.complete_iff.mpr
  refine ⟨hg,?_⟩
  rw [Common.height_eq]
  apply Ordinal.iSup_le
  intro n
  have e : Snoc.first (n+1) = Common.convert (Common.marker n) :=
    Subtype.ext (stable (marker n) (h _).choose_spec)
  rw [e,Common.rank_convert ((Common.agreement_iff.mp hg).1 _)]
  exact Order.succ_le_iff.mpr (Common.term_below _)

theorem by_rank (a : exbOT.State) {k : Nat} (h : search a k = some M)
    (hr : Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a.1) : M = (Common.convert a).1 := by
  have hs := search_sound h
  have hn : M ≠ SRO := by rintro rfl; exact not_val_SRO _ hs.2
  let A : trio.State := ⟨M,hs.1,hn⟩
  have he : BMRank.rank A = Term.val a.1 := (bm4_rank A).trans hr
  have hd : Common.Domain a := by unfold Common.Domain; rw [← he]; exact Common.below A
  exact congrArg Subtype.val (Common.injective (he.trans (Common.rank_convert hd).symm))

def Exact (a : exbOT.State) := ∃ k M, search a k = some M ∧
    Rewrite.rank (bmsAllL_wf 2) (asBms M) = Term.val a.1

theorem exact_below {a : exbOT.State} (ha : readTerm a.1 ≤ Powers.ceiling) : Exact a := by
  obtain ⟨k,hk⟩ := agrees ha
  exact ⟨k,_,hk k le_rfl,rank ha (hk k le_rfl)⟩

theorem exact_iff : Complete ↔ ∀ a : exbOT.State, Powers.ceiling < readTerm a.1 → Exact a := by
  constructor
  · intro h a _
    obtain ⟨k,hk⟩ := complete_iff.mp h a
    exact ⟨k,_,hk,(bm4_rank _).symm.trans (Common.rank_convert ((Common.convert_iff.mp h).1 _))⟩
  intro h
  apply complete_iff.mpr
  intro a
  have ht : Exact a := (lt_or_ge Powers.ceiling (readTerm a.1)).elim (h a) exact_below
  obtain ⟨k,M,hk,hr⟩ := ht
  exact ⟨k,by rw [← by_rank _ hk hr]; exact hk⟩

theorem marker_iff (n : Nat) : Exact (Common.marker n) ↔
    BMRank.rank (Snoc.first (n+1)) = Term.val (Common.marker n).1 := by
  constructor
  · rintro ⟨k,M,hk,hr⟩
    rw [stable hk (marker n)] at hr
    exact (bm4_rank _).trans hr
  exact fun h => ⟨_,_,marker n,(bm4_rank _).symm.trans h⟩

end Ytosk.Inverse.Search

#print axioms Ytosk.Inverse.Search.checked
#print axioms Ytosk.Inverse.Search.succeeds
#print axioms Ytosk.Inverse.Search.agrees
#print axioms Ytosk.Inverse.Search.rank
#print axioms Ytosk.Inverse.Search.run_iff
#print axioms Ytosk.Inverse.Search.marker
#print axioms Ytosk.Inverse.Search.complete_iff
#print axioms Ytosk.Inverse.Search.exact_iff
#print axioms Ytosk.Inverse.Search.marker_iff

