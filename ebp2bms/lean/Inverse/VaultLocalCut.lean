import Inverse.VaultLocalWindow
import Ytosk.V3ALbESet

/-! # The changed calls strictly before the copy root -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Local
open ALbE LB
variable (h : Cut M r)
include h

omit h in
theorem same (hs₀ : standard M) (hl : r+1=M.length) (hz₀ : entry M 2 r = 0) (hs : Socket.Partial M (r) σ) (hi : i < r) :
    (¬ DepX M (r) true i → (valuation M).o i = σ.o i) ∧
    (¬ DepX M (r) false i → (valuation M).v i = σ.v i) := by

  obtain ⟨rk,hr⟩ := rk_std hs₀.1 hs₀.2
  let E := fun b j => r ≤ j ∨ DepX M (r) b j
  have le {c} (hc : c < M.length) (hd : ¬ DepX M (r) true c) : ¬ E true c := by
    rintro (hh|hh)
    · exact hd (by rw [show c = r by omega];exact .leaf)
    exact hd hh
  have key : (¬ E true i → (valuation M).o i = σ.o i) ∧
      (¬ E false i → (valuation M).v i = σ.v i) := by
    refine cons_agree E (consistent hs₀.1 hs₀.2) hr
      (fun j _ hj => (hs j (lt_of_not_ge (fun hv => hj (.inl hv)))).1)
      (fun j _ hj => (hs j (lt_of_not_ge (fun hv => hj (.inl hv)))).2) ?_ ?_ i (by omega)
    · intro j _ hj
      exact ⟨fun hh => hj (hh.imp_right DepX.ov),fun c hc hb => le (mem_children hc).2
        (fun hh => hj (.inr (.ochild hc hb.1 hb.2 hh)))⟩
    intro j _ hj he
    have ht : j < r := lt_of_not_ge fun hv => hj (.inl hv)
    refine ⟨fun c hc hh => ?_,fun hz c hc hh => ?_,fun hz c hc hb k hk => le (mem_children hk).2
      (fun hh => hj (.inr (.vbump he hz hc hb hk hh)))⟩
    · exact hh.elim (fun hv => (not_le_of_gt ((par_lt _ _ _ _ hc).trans ht)) hv)
        (fun hv => hj (.inr (.vpar he hc hv)))
    exact hh.elim (fun hv => (not_le_of_gt (reads_lt_x (r:=r) (L:=0) hl hz₀ ht (.inr ⟨hz,hc⟩))) hv)
      (fun hv => hj (.inr (.vupg he hz hc hv)))
  exact ⟨fun hd => key.1 (not_or.mpr ⟨hi.not_ge,hd⟩),fun hd => key.2 (not_or.mpr ⟨hi.not_ge,hd⟩)⟩


def changed (M : Mat) (r : Nat) (b : Bool) (i : Nat) :=
  DepX (M.take (r+1)) r b i ∨ (b = false ∧ i = r)

def chain (M : Mat) (r : Nat) (b : Bool) (i : Nat) :=
  DepX (M.take (r+1)) r b i ∧ (i < r ∨ (b = true ∧ i = r))

theorem len : r+1 = (M.take (r+1)).length := by
  rw [List.length_take,Nat.min_eq_left h.size]

theorem zero : entry (M.take (r+1)) 2 r = 0 := by
  rw [entry_take _ _ (by omega),h.zero]

theorem off (hs : Socket.Partial (M.take (r+1)) r σ) (hi : i < r+1) :
    (¬ changed M r true i → σ.o i = (valuation M).o i) ∧
    (¬ changed M r false i → σ.v i = (valuation M).v i) := by
  rcases (show i ≤ r by omega).eq_or_lt with rfl|hi'
  · exact ⟨fun hh => absurd (.inl .leaf) hh,fun hh => absurd (.inr ⟨rfl,rfl⟩) hh⟩
  have ht := same (Sibling.take h.std) (len h) (zero h) hs hi'
  have hu := same (Sibling.take h.std) (len h) (zero h) h.partial_read hi'
  exact ⟨fun hh => (ht.1 (fun hv => hh (.inl hv))).symm.trans (hu.1 (fun hv => hh (.inl hv))),
    fun hh => (ht.2 (fun hv => hh (.inl hv))).symm.trans (hu.2 (fun hv => hh (.inl hv)))⟩

theorem counted (hi : i < r) (hj : j ∈ children (M.take (r+1)) i) :
    Counted (M.take (r+1)) i j ↔ Counted M i j := by
  classical
  have he := h.cnt_eq (ρ:=⟨fun _ => one, fun _ => z⟩) hi hj
  rw [cnt_eq_ite,cnt_eq_ite] at he
  split_ifs at he <;> simp_all only [iff_self,one,reduceCtorEq]

omit h in
theorem skipped {M : Mat} :
    (col M j = bump M i ∨ (isUpg M j = true ∧ topped M j = true)) ↔ ¬ Counted M i j := by
  unfold Counted
  tauto

theorem shapeO (hq : par (M.take (r+1)) 0 r = some q)
    (hi : i < r) (hd : DepX (M.take (r+1)) r true i) :
    OShapeS M (changed M r) (chain M r) i := by
  have hs := Sibling.take (i:=r+1) h.std
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  have ho := oShapeD_of_oShape hi hd
    (hOS_t1 (len h) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab (zero h) hq i hi hd)
  unfold OShapeS
  unfold WfQrL10.OShapeD at ho
  rw [← h.kids hi]
  simp only [skipped] at ho ⊢
  rcases ho with ⟨hv,hh⟩|⟨hv,K,c,R,hk,hb,hu,hr,hl,hc⟩
  · exact .inl ⟨⟨hv,.inl hi⟩, fun j hj hh' => hh j hj ((counted h hi hj).mpr hh')⟩
  have hm : c ∈ children (M.take (r+1)) i := by simp [hk]
  have he := (counted h hi hm).mp ⟨hb,hu⟩
  refine .inr ⟨not_or.mpr ⟨hv,fun e => hi.ne e.2⟩,K,c,R,hk,he.1,he.2,?_,?_,hc,?_⟩
  · intro j hj ht
    exact hr j hj ((counted h hi (by simp [hk,hj])).mpr ht)
  · intro j hj ht hd'
    exact hl j hj ((counted h hi (by simp [hk,hj])).mpr ht)
      (hd'.resolve_right fun e => Bool.noConfusion e.1)
  have ht := (mem_children hm).2
  rw [← len h] at ht
  exact (show c ≤ r by omega).lt_or_eq.imp_right (fun e => ⟨rfl,e⟩)

theorem shapeV (hq : par (M.take (r+1)) 0 r = some q)
    (hi : i < r) (hd : DepX (M.take (r+1)) r false i) :
    VShapeS M (changed M r) (chain M r) i := by
  have hs := Sibling.take (i:=r+1) h.std
  have I := ((sInvX_std' hs.1).resolve_left hs.2).toSInv
  obtain ⟨he,hp,hv⟩ := dv_shape (len h) I.r0p I.z2 I.sibDec I.z1c I.uat I.uab (zero h) hq hi hd
  have hil : i < r+1 := by omega
  unfold VShapeS
  rw [← entry_take M 1 hil,← par_take M 1 i hil,← entry_take M 2 hil,← h.kids hi]
  refine ⟨he,fun j hj => not_or.mpr ⟨hp j hj,fun e => ((par_lt _ _ _ _ hj).trans hi).ne e.2⟩,?_⟩
  rcases hv with ⟨hz,hu,hl,hh⟩|⟨hz,K,R,j,c,hk,hb,hr,hc,hR,hK⟩
  · rw [upg_take M (by omega : i+1 < r+1)] at hu
    exact .inl ⟨hz,_,hu,hh,.inl hl⟩
  have hj : j ∈ children (M.take (r+1)) i := by simp [hk]
  have hjl := (mem_children hj).2
  rw [← len h] at hjl
  have hj' : j < r := by
    by_contra! ha
    have := e2_of_col hb
    rw [show j=r by omega,zero h] at this
    contradiction
  rw [col_take M (by omega : j < r+1),bump_take M hil] at hb
  have hcl := (mem_children (show c ∈ children (M.take (r+1)) j by simp [hr])).2
  rw [← len h] at hcl
  refine .inr ⟨hz,K,R,j,c,hk,hb,(h.kids hj').symm.trans hr,⟨hc,?_⟩,?_,?_⟩
  · exact (show c ≤ r by omega).lt_or_eq.imp_right (fun e => ⟨rfl,e⟩)
  · exact fun d he => not_or.mpr ⟨hR _ he,fun e => Bool.noConfusion e.1⟩
  intro d he hd' e he'
  have hdl := (mem_children (show d ∈ children (M.take (r+1)) i by simp [hk,he])).2
  rw [← len h] at hdl
  have hdl' : d < r := by
    by_contra! ha
    have := e2_of_col hd'
    rw [show d=r by omega,h.zero] at this
    contradiction
  rw [← h.kids hdl'] at he'
  exact not_or.mpr ⟨(hK d he e he').2,fun e => Bool.noConfusion e.1⟩

#print axioms shapeO
#print axioms shapeV
end Local
end Ytosk.Inverse.ThirdRow

