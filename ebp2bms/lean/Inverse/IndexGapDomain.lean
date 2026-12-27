import Inverse.IndexSearch

/-! # The exact cofinality domain when witnesses must be accepted by convert? -/
namespace Ytosk.Inverse.Index.Extension
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b c : exbOT.State} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Witness (low lowM num)
variable (Y : exbE0.State)


open BMRank (rank)
open Locate
variable {D E : trio.State}

def CofinalAt (a : exbOT.State) (ha : Domain a) :=
  ∀ C, (bmsAllL 2).Rel C (raw a ha) →
    ∃ b, ∃ hb : Domain b, exbOT.Rel b a ∧ ReflTransGen (bmsAllL 2).Rel C (raw b hb)

theorem prev_bound (n : Nat) (hb : Domain b) (hl : b.1 < (member X (n+1)).1) :
    b.1 ≤ (member X n).1 := by
  apply Term.le_iff_lt_or_eq.mpr
  rcases hb with ⟨i,rfl⟩|⟨Y,i,rfl⟩
  · exact .inl (num_member X i n)
  rcases Term.lt_trichotomy Y.1 X.1 with h|h|h
  · exact .inl (term_cross Y X h _ _)
  · obtain rfl : Y = X := Subtype.ext h
    rw [member_eq,member_eq] at hl ⊢
    rcases lt_trichotomy i n with h|h|h
    · exact .inl (TrioSucc.member_lt _ h)
    · exact .inr (by rw [h])
    rcases (show n+1 ≤ i from h).eq_or_lt with e|e
    · subst i;exact (Term.lt_irrefl _ hl).elim
    exact (Term.lt_irrefl _ (Term.lt_trans hl (TrioSucc.member_lt _ e))).elim
  exact (Term.lt_irrefl _ (Term.lt_trans hl (term_cross X Y h _ _))).elim

theorem member_live (n : Nat) : live (output _ (member_dom X (n+1))).1 := by
  change live (translate (member X (n+1)).1)
  rw [on_member]
  by_cases hn : X.1 = .nil
  · rw [hn,towerMatrix,ladder_eq,rail_append]
    exact live_last _ _ _ (by omega)
  cases hz : sZ X.1 with
  | true =>
    rw [TrioSucc.towerMatrix_pz hn hz,← show (next X).1 = X.1.addT Term.t1 from rfl,← mapped,
      shape_double (next X) X rfl hn hz,rail_append,← List.append_assoc]
    exact live_last _ _ _ (by omega)
  | false =>
    have ht : Twin (ofL (towerMatrix X.1 (n+1))) 0 z (readTerm X.1) (tower (readTerm X.1) z (n+1)) := by
      have app (A B : List (List Nat)) : ofL (A ++ B) = ofL A ++ ofL B := List.map_append
      rw [TrioSucc.towerMatrix_lim_succ hn hz,app,app,ladder_eq]
      simpa only [add_z_left] using twin_units n (allNil_of_state X) X.2.1 hn 0 0 z hz
    have h := ht.len
    have hi := ht.later (by omega : 0 < (ofL (towerMatrix X.1 (n+1))).length-1) (by omega)
    intro he
    exact hi.ne' (e0_of_col he)

theorem intermediate (hv : live D.1) (hl : rank E < rank D) :
    ∃ n, rank E < rank (trio.step D (n+1)) := by
  have hn : D.1 ≠ [] := by intro h;rw [h] at hv;exact hv rfl
  rw [BMRank.eqn D hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨i,hi⟩ := hl
  refine ⟨i,(Order.lt_succ_iff.mp hi).trans_lt (Peel.lex.mpr ?_)⟩
  obtain ⟨Q,hq⟩ := expansion_prefix D.1 (Nat.le_succ i)
  have ht := Cursor.growth D.2.1 hv (Nat.lt_succ_self i)
  change (expand D.1 i).length < (expand D.1 (i+1)).length at ht
  change TRIO.seqlex (expand D.1 i) (expand D.1 (i+1))
  rw [hq] at ht ⊢
  exact TRIO.seqlex_prefix (by intro h;rw [h,List.append_nil] at ht;exact lt_irrefl _ ht) _

theorem gap_step (n : Nat) :
    ∃ C, (bmsAllL 2).Rel C (raw _ (member_dom X (n+1))) ∧
      ∀ b, ∀ hb : Domain b, b.1 < (member X (n+1)).1 →
        TransGen (bmsAllL 2).Rel (raw b hb) C := by
  let D := output _ (member_dom X (n+1))
  have h := member_live X n
  have hn : D.1 ≠ [] := by intro he;change D.1 = [] at he;change live D.1 at h;rw [he] at h;exact h rfl
  have hl := strict (member_dom X n) (member_dom X (n+1))
    (by rw [member_eq,member_eq];exact TrioSucc.member_lt _ (Nat.lt_succ_self _))
  obtain ⟨i,hi⟩ := intermediate h hl
  refine ⟨embed (trio.step D (i+1)),⟨?_,i,expand_bridge D.2.1 i⟩,?_⟩
  · change toL D.1 ≠ []
    simpa [toL] using hn
  intro b hb hlt
  apply raw_reach.mpr
  apply lt_of_le_of_lt _ hi
  rcases Term.le_iff_lt_or_eq.mp (prev_bound X n hb hlt) with hl|he
  · exact (strict _ _ hl).le
  obtain rfl : b = member X n := Subtype.ext he
  exact le_rfl

#print axioms gap_step


theorem not_cofinal (n : Nat) : ¬ CofinalAt _ (member_dom X (n+1)) := by
  intro h
  obtain ⟨C,hc,hu⟩ := gap_step X n
  obtain ⟨b,hb,hr,he⟩ := h C hc
  have hh := hu b hb ((read_lt _ _).mp ((source_reach _ _).mp (.single hr)))
  have ht := rank_lt_of_transGen hh
  rcases reflTransGen_iff_eq_or_transGen.mp he with rfl|he
  · exact lt_irrefl _ ht
  exact ht.not_gt (rank_lt_of_transGen he)

theorem num_cofinal (n : Nat) (ha : Domain (num n)) : CofinalAt _ ha := by
  intro C hc
  rw [raw,show output _ ha = Witness.zeros n from Subtype.ext (on_num n)] at hc
  obtain ⟨hn,i,rfl⟩ := hc
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    have hb : Domain (num n) := .inl ⟨_,rfl⟩
    refine ⟨_,hb,⟨(by intro he;cases he),i,(Witness.num_step _ _).symm⟩,?_⟩
    rw [raw,show output _ hb = Witness.zeros n from Subtype.ext (on_num n),
      ← show embed (trio.step (Witness.zeros (n+1)) (i+1)) =
        (bmsAllL 2).step (embed (Witness.zeros (n+1))) i from expand_bridge (Witness.zeros (n+1)).2.1 i,Witness.zeros_step]

theorem cofinal_iff (ha : Domain a) :
    CofinalAt a ha ↔ TrioDom a ∨ ∃ n, a = num n := by
  constructor
  · intro h
    have hd := ha
    rcases hd with hh|⟨X,n,rfl⟩
    · exact .inr hh
    cases n with
    | zero => left;rw [member_zero];exact trioSource_dom _
    | succ n => exact (not_cofinal X n h).elim
  rintro (h|⟨n,rfl⟩)
  · exact cofinal_at h
  exact num_cofinal _ _

theorem escapes (n : Nat) :
    ∃ b, exbOT.Rel b (member X (n+1)) ∧ ¬ Domain b := by
  have hn : (member X (n+1)).1 ≠ .nil := by rw [member_eq];intro he;cases he
  let x := readTerm (member X n).1
  have hh : Term.OT (writeTerm (succ x)) := (read_ot _).mp (by
    rw [read_write];exact isOT_succ ((read_ot _).mpr (member X n).2.1))
  have hl : writeTerm (succ x) < (member X (n+1)).1 := by
    rw [← read_lt,read_write]
    have hv (j : Nat) : readTerm (member X j).1 = term (readTerm X.1) j := step_value (next X) X rfl j
    unfold x
    rw [hv,hv]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_lt _ _⟩)⟩))
  obtain ⟨i,hi⟩ := Term.exbOT_exists_le_step (member X (n+1)) hn hh hl
  refine ⟨_,⟨hn,i,rfl⟩,fun hd => ?_⟩
  have hb := prev_bound X n hd ((read_lt _ _).mp ((source_reach _ _).mp (.single ⟨hn,i,rfl⟩)))
  have hu : readTerm (writeTerm (succ x)) ≤ x := ((read_le _ _).mpr hi).trans ((read_le _ _).mpr hb)
  rw [read_write] at hu
  exact (lt_succ_self x).not_ge hu


theorem step_closed_iff (ha : Domain a) :
    (∀ b, exbOT.Rel b a → Domain b) ↔ CofinalAt a ha := by
  constructor
  · intro h
    have hd := ha
    rcases hd with ⟨n,rfl⟩|⟨X,n,rfl⟩
    · exact num_cofinal _ _
    cases n with
    | zero =>
      apply (cofinal_iff _).mpr
      left;rw [member_zero];exact trioSource_dom _
    | succ n =>
      obtain ⟨b,hb,hu⟩ := escapes X n
      exact (hu (h b hb)).elim
  intro h b hr
  rcases (cofinal_iff ha).mp h with ho|⟨n,rfl⟩
  · exact domain_iff.mpr (.inr ⟨_,ho,hr⟩)
  obtain ⟨hn,k,rfl⟩ := hr
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact .inl ⟨_,Witness.num_step _ _⟩

theorem misses (n : Nat) :
    ∃ C, (bmsAllL 2).Rel C (raw _ (member_dom X (n+1))) ∧
      ∀ b, ∀ hb : Domain b, raw b hb ≠ C := by
  obtain ⟨C,hc,hu⟩ := gap_step X n
  refine ⟨C,hc,?_⟩
  intro b hb he
  rw [← he] at hc hu
  have hl := (reach _ _).mp (.single hc)
  have hh := hu b hb ((read_lt _ _).mp ((source_reach _ _).mp hl))
  exact lt_irrefl _ (rank_lt_of_transGen hh)

#print axioms cofinal_iff
#print axioms step_closed_iff
#print axioms escapes
#print axioms misses
end Ytosk.Inverse.Index.Extension

