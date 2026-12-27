import Inverse.WidthAgreement
import Inverse.GroveCap
import Ytosk.V3ALbCTerm

/-! # The terms at the remaining possible first disagreements -/
namespace Ytosk.Inverse.Width
open T Relation Forest Graft
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
open BMRank (rank value Correct)
open Weak (Base)
open Grove
variable {A B : trio.State} {a : exbOT.State} {x y p b t c : T}
noncomputable section

def floorTerm : T := Low.part Peak.bound

def High (x : T) : Prop := Diagonal.ceiling < x ∧
  ∃ b, x = psi z b z ∧ ∀ q ∈ summands b, floorTerm < q

def critical (x : T) : Bool :=
  match x with
  | z => false
  | psi a b c => lt Diagonal.ceiling x && decide (a = z) && decide (c = z) &&
      (summands b).all (lt floorTerm)

theorem critical_iff : critical x = true ↔ High x := by
  cases x with
  | z => simp [critical,High]
  | psi a b c =>
    simp only [critical,High,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,← lt_iff_lt,
      T.psi.injEq]
    constructor
    · rintro ⟨⟨⟨h,rfl⟩,rfl⟩,hh⟩; exact ⟨h,b,⟨rfl,rfl,rfl⟩,hh⟩
    · rintro ⟨h,b,⟨rfl,rfl,rfl⟩,hh⟩; exact ⟨⟨⟨h,rfl⟩,rfl⟩,hh⟩

theorem nearby (h : Weak.Blocks.Pending Peak.rule A) (ih : Earlier A)
    {α : Ordinal.{0}} (hl : α < rank A) :
    ∃ b, isOT (psi z b z) = true ∧ (∀ q ∈ summands b, floorTerm ≤ q) ∧
      α < value (psi z b z) ∧ value (psi z b z) < rank A := by
  have pick (B : trio.State) (g : Weak.Blocks.Edge Peak.band B) (hb : α < rank B)
      (hu : rank B < rank A) :
      ∃ b, isOT (psi z b z) = true ∧ (∀ q ∈ summands b, floorTerm ≤ q) ∧
        α < value (psi z b z) ∧ value (psi z b z) < rank A := by
    have ht := ih B (BMRank.rank_lt_iff.mp hu)
    obtain ⟨b,s⟩ := Weak.base g.large.atomic g.large.free ht
    have he := (BMRank.of_tree (A := B) ht).2.trans (congrArg value s.tree.eval)
    exact ⟨b,s.tree.data.2.2.ot,s.ge (Weak.Higher.strong Peak.step g ht),
      hb.trans_eq he,he.symm.trans_lt hu⟩
  obtain ⟨B,hb,hα,hf,hu⟩ := (Weak.Blocks.low h.1 Peak.rule.high).nearby hl h.2.1
  by_cases hc : Weak.Blocks.Clean Peak.band B.1
  · exact pick B ⟨hb,hc,hf⟩ hα hu
  obtain ⟨D,g,hd,hb'⟩ := Weak.Blocks.cover Peak.rule hb hf hc
  exact pick _ (Weak.Blocks.next Peak.rule g) (hα.trans hb') (h.2.2 _ g (hd.trans hu))

theorem small_end (ho : isOT b = true) (hq : ∃ q ∈ summands b, q ≤ t) :
    ∃ p y, b = app p y ∧ y ≠ z ∧ y ≤ t := by
  induction b with
  | z => simp [summands] at hq
  | psi s a b _ _ ih =>
    cases b with
    | z =>
      simp [summands] at hq
      exact ⟨z,_,rfl,by simp,hq⟩
    | psi u v w =>
      obtain ⟨p,y,hp,hy,ht⟩ := ih (isOT_rest ho) (by
        obtain ⟨q,hq,hqt⟩ := hq
        rcases List.mem_cons.mp hq with rfl|h
        · exact ⟨_,List.mem_cons_self,((isOT_psi_iff.mp ho).2.2.2.1).trans hqt⟩
        exact ⟨q,h,hqt⟩)
      exact ⟨psi s a p,y,by rw [app_psi,← hp],hy,ht⟩


theorem shape (h : Weak.Blocks.Pending Peak.rule A) (ih : Earlier A)
    (hr : rank Diagonal.roof < rank A) (ho : isOT x = true)
    (hx : x < Om one) (he : rank A = value x) : High x := by
  have hh : Diagonal.ceiling < x := by
    have ht := Diagonal.roof_tree
    have hb := (BMRank.of_tree (A := Diagonal.roof)
      (by unfold Certified;rw [ht.eval];exact ht)).2.trans (congrArg value ht.eval)
    rw [hb,he,BMRank.value_lt ht.data.2.2.ot ho] at hr
    exact hr
  have closer : ∀ y, isOT y = true → y < x →
      ∃ c, (∀ q ∈ summands c, floorTerm ≤ q) ∧ y < psi z c z ∧ psi z c z < x := by
    intro y hy hl
    obtain ⟨c,hc,hg,hl,hu⟩ := nearby h ih (((BMRank.value_lt hy ho).mpr hl).trans_eq he.symm)
    rw [he] at hu
    exact ⟨c,hg,(BMRank.value_lt hy hc).mp hl,(BMRank.value_lt hc ho).mp hu⟩
  refine ⟨hh,?_⟩
  cases x with
  | z => exact (not_lt_z _ hh).elim
  | psi s b c =>
    have hz : s = z := lt_one_iff.mp ((lt_om_iff.mp hx).resolve_left (by simp))
    subst s
    have hz : c = z := by
      by_contra hn
      obtain ⟨u,_,hl,hu⟩ := closer (psi z b z) (isOT_head ho)
        (psi_lt_psi.mpr (.inr (.inr ⟨rfl,rfl,z_lt_of_ne_z hn⟩)))
      exact hl.not_ge (head_le_of_lt hu)
    subst c
    refine ⟨b,rfl,?_⟩
    intro q hq
    by_contra! hlow
    obtain ⟨p,y,rfl,hn,hy⟩ := small_end (isOT_arg ho) ⟨q,hq,hlow⟩
    obtain ⟨u,hg,hl,hu⟩ := closer _ (Logarithm.cut_ot ho)
      (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of hn⟩))
    have hpu := ((psi_lt_psi_z_iff.mp hl).resolve_left (lt_irrefl _)).2
    have hup := ((psi_lt_psi_z_iff.mp hu).resolve_left (lt_irrefl _)).2
    exact hup.not_ge (ALbC.app_le_of_lt_ge hpu fun r hr => hy.trans (hg r hr))

theorem candidate (h : Weak.Blocks.Pending Peak.rule A) (ih : Earlier A)
    (hr : rank Diagonal.roof < rank A) :
    ∃ a : exbOT.State, rank A = Term.val a.1 ∧ critical (readTerm a.1) = true ∧
      Term.val a.1 ≤ Term.val (Common.marker (budget A.1.length)).1 := by
  have hb := Common.bounded (A := A) fun B hB => by
    have he := BMRank.of_tree (A := B) (ih B (.single hB))
    exact ⟨he.1,he.2.le⟩
  obtain ⟨a,ha,_⟩ := (Common.matched_term A).mpr (hb.trans_lt (Common.term_below _))
  exact ⟨a,ha,critical_iff.mpr (shape h ih hr ((read_ot _).mpr a.2.1) ((read_lt _ _).mpr a.2.2)
    (by rw [value,write_read,ha])),ha ▸ hb⟩

end
end Ytosk.Inverse.Width
#print axioms Ytosk.Inverse.Width.shape
#print axioms Ytosk.Inverse.Width.candidate
