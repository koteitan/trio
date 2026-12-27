import Inverse.LinkRow

/-! # Replaying the penultimate marker after the lowered column -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace LinkFirst
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}
open Principal (standard)
open Sibling
variable {t q l : Nat} {ρ : Valn}

structure Double (M : Mat) (p r q t j n : Nat) (L K : List (Mat × T)) (ρ : Valn) : Prop where
  root : col M p = (j*2,j,0)
  kids : children M p = [p+1,t]
  left : Tag M p (p+1) j L ρ [r]
  right : Tag M p t j L ρ []
  track : Row M r q (j+1) n K ρ
  endAt : t = q+n+1
  base : par M 0 r = some (p+1)

theorem make_double (he : M = P ++ block j L ++ lastPart (j+1) n K ++ tailBlock j L)
    (ht : Sound L) (hd : Placed 0 K) (hc : Cons M ρ) :
    ∃ r q t, Double M P.length r q t j n L K ρ := by
  let p := P.length
  let R := P ++ block j L
  let U := lastPart (j+1) n K
  let r := R.length
  let q := (R ++ block (j+1) K).length
  let t := (R ++ U).length
  have hl : r = p+1+1+(pieces L).length := by
    simp [r,R,p,block_len,Layers.size,span];omega
  have hrq : r < q := by simp [r,q,part_eq]
  have he' : t = q+n+1 := by simp [t,U,q,lastPart,stop,Nat.add_assoc]
  have hm : M.length = t+1+(pieces L).length := by
    change M = R ++ U ++ tailBlock j L at he
    rw [he,List.length_append,tailBlock,List.length_cons,band_length];unfold t;omega
  have hp : col M p = (j*2,j,0) := by
    simp only [he,List.append_assoc,part_eq];exact Blocks.col_right P _ 0
  have hq : col M (p+1) = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc,List.append_assoc,part_eq,Blocks.col_right];rfl
  have ht' : col M t = (j*2+1,j+1,1) := by
    rw [he];exact Blocks.col_right (R++U) (tailBlock j L) 0
  have h : Row M r q (j+1) n K ρ := by
    apply make_row (Q := tailBlock j L) (P := R) _ hd.1 hc
    · intro;rw [e0_of_col (show col (tailBlock j L) 0 = (j*2+1,j+1,1) from rfl)];omega
    simp only [he,R,lastPart,List.append_assoc]
  have hu : col M r = (j*2+2,j+1,0) := by rw [h.root,show (j+1)*2 = j*2+2 by omega]
  have hv : BandView M (p+1+1) (j*2+2) (j+1) L ρ := by
    let A := P ++ [(j*2,j,0)]
    rw [show p+1 = A.length by simp [A,p]]
    refine band_after (Q := U ++ tailBlock j L) ?_ ht hc ?_
    · simp [A,he,part_eq,tailBlock,U]
    intro
    rw [show j*2+2 = (j+1)*2 by omega]
    simp only [U,lastPart,part_eq];rfl
  have hw : BandView M (t+1) (j*2+2) (j+1) L ρ :=
    band_after (P := R ++ U) (Q := []) (by rw [List.append_nil];exact he) ht hc (by simp)
  have hg (i : Nat) (hi : r < i) (hi' : i < t) : j*2+2 < entry M 0 i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    have hh : i < U.length := by unfold t at hi'; rw [List.length_append] at hi';unfold r at hi;omega
    rw [← entry_take _ _ hi',show M.take t = R ++ U by rw [he];exact List.take_left,Blocks.ent_right]
    by_cases hx : i < (block (j+1) K).length
    · rw [show U = _ ++ _ from rfl,← entry_take _ _ hx,List.take_left]
      exact lt_of_eq_of_lt (by omega : j*2+2 = (j+1)*2) ((alone hd (j+1) z).later (by omega) hx)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hx)
    rw [show U = _ ++ _ from rfl,Blocks.ent_right]
    simp only [U,lastPart,stop,List.length_append,List.length_singleton,rail_len] at hh
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hl
    · rw [e0_of_col (end_col _ _ _)];omega
    rw [e0_of_col (stop_col hl)];omega

  have hx (i : Nat) (hi : p+1 < i) (hi' : i < t) : j*2+2 ≤ entry M 0 i := by
    rcases lt_trichotomy i r with hh|rfl|hh
    · exact hv.past _ hi (by omega)
    · exact (e0_of_col hu).symm.le
    exact (hg _ hh hi').le
  have hy (i : Nat) (hi : p < i) (hi' : i < M.length) : j*2+1 ≤ entry M 0 i := by
    rcases (show p+1 ≤ i by omega).eq_or_lt with rfl|hi
    · exact (e0_of_col hq).symm.le
    rcases lt_trichotomy i t with hh|rfl|hh
    · exact Nat.le_of_succ_le (hx _ hi hh)
    · exact (e0_of_col ht').symm.le
    exact Nat.le_of_succ_le (hw.past _ hh (by omega))
  have hk : children M p = [p+1,t] := by
    apply eq_of_sorted_mem _ _ (children_sorted _ _) (by simp;omega)
    intro i
    rw [children_between (by rw [e0_of_col hp]) (by omega) le_rfl (by omega)
      (fun _ => e0_of_col hq) hy,List.mem_cons,List.mem_singleton]
    constructor
    · rintro ⟨hi,hi',hh⟩
      rcases (show p+1 ≤ i by omega).eq_or_lt with e|e
      · exact .inl e.symm
      rcases lt_trichotomy i t with h'|h'|h'
      · have := hx _ e h';omega
      · exact .inr h'
      have := hw.past i h' (by omega);omega
    rintro (rfl|rfl)
    · exact ⟨by omega,by omega,e0_of_col hq⟩
    exact ⟨by omega,by omega,e0_of_col ht'⟩
  have hf (i : Nat) (hi : i ∈ children M p) (hc : col M i = (j*2+1,j+1,1)) :
      par M 1 i = some p := by
    rw [par,(mem_children_iff.mp hi).2,climb,if_pos (by simp [e1_of_col hp,e1_of_col hc])]
  have h1 := tag_kids hv hq hl (show r ≤ t by omega) (by omega)
    (fun _ => by rw [e0_of_col ht'];omega) (fun _ => e0_of_col hu) hg
  rw [if_pos (by omega)] at h1
  have h2 := tag_kids hw ht' hm le_rfl le_rfl (by omega) (by omega) (by intros;omega)
  rw [if_neg (by omega),List.append_nil] at h2
  refine ⟨r,q,t,hp,hk,⟨by omega,hq,hf (p+1) (by simp [hk]) hq,hv,h1,.inr ⟨r,rfl,e2_of_col hu⟩⟩,
    ⟨by omega,ht',hf _ (by simp [hk]) ht',hw,by rw [List.append_nil,h2],.inl rfl⟩,h,he',?_⟩
  exact (mem_children_iff.mp (by rw [h1];simp : r ∈ children M (p+1))).2


namespace Double
variable (u : Double M p r q t j n L K ρ)
include u

theorem colR : col M r = (j*2+2,j+1,0) := by
  rw [u.track.root,show (j+1)*2 = j*2+2 by omega]

theorem first : par M 1 r = some p := by
  have hp := (mem_children_iff.mp (show p+1 ∈ children M p by rw [u.kids];simp)).2
  have hr := par_lt _ _ _ _ u.base
  rw [par,u.base,climb,e1_of_col u.colR,e1_of_col u.left.atCol,if_neg (by simp),hp]
  cases r with
  | zero => omega
  | succ => rw [climb,e1_of_col u.root,if_pos (by simp)]

theorem last_upgrade : upg M (q+n) = some t := by
  have := u.right.lt
  have he := u.endAt
  rw [upg,e1_of_col u.track.tip,e2_of_col u.track.tip,
    if_neg (by omega),u.track.parent_eq le_rfl,if_pos rfl,u.first,← he]
  simp [e0_of_col u.root,e2_of_col u.root,u.right.parent,u.right.atCol]

theorem early_upgrade : upg M r = some (p+1) := by
  have hh := par_lt _ _ _ _ u.base
  have hi := u.track.mark.lt
  have he := u.track.mark.atCol
  rw [upg,e1_of_col u.colR,e2_of_col u.colR,if_neg (by omega),u.first]
  simp only [e0_of_col u.root,e2_of_col u.root]
  rw [if_neg (by simp [he]),u.base,climb]
  simp [u.left.parent,u.left.atCol,e0_of_col u.left.atCol,e0_of_col he]

theorem erased : cnt M ρ p t = z := by
  have hu : isUpg M t = true := by
    rw [isUpg,List.any_eq_true]
    exact ⟨_,List.mem_range.mpr u.track.len,by simp [u.last_upgrade]⟩
  have ht : topped M t = true := by
    rw [topped,u.right.kids,List.append_nil]
    split
    · rfl
    rename_i he
    simp [u.right.bump (List.mem_of_getLast? he)]
  simp [cnt,hu,ht]

theorem value (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) (hd : Placed 0 L)
    (hk : Placed 0 K) (ex : add a (unit L) = x) (es : add x (unit K) = s)
    (g : Gap s (tower s (Om x) n)) :
    ρ.o p = psi a (psi s (tower s (Om x) n) z) z := by
  have ho : isOT x = true := ex ▸ isOT_add ha (single hd).1
  have ht : last x = unit L := by
    obtain ⟨u,v,e⟩ := (single hd).2
    rw [← ex,e,last_add]
  have lv := (u.left.subscript hc hv ha hd).trans ex
  have rv := (u.right.subscript hc hv ha hd).trans ex
  have hr : ρ.v r = x := by
    rw [(hc _ (by have := u.track.mark.lt;omega : r < M.length)).2,vRhs,e1_of_col u.colR,
      e2_of_col u.colR,if_neg (by omega),if_pos rfl,u.first,vOpt,hv,u.early_upgrade]
    simp only [lv,ht,ex,sf_ot ho]
  have hf : ρ.v (q+n) = x := by
    rw [(hc _ u.track.len).2,vRhs,e1_of_col u.track.tip,e2_of_col u.track.tip,if_neg (by omega),
      if_pos rfl,u.track.parent_eq le_rfl,if_pos rfl,u.first,vOpt,hv,u.last_upgrade]
    simp only [rv,ht,ex,sf_ot ho]
  have hh := u.track.read hc hr ho hk es g hf
  have hl := g.valid ho
  have h₁ : col M (p+1) ≠ bump M p := by rw [u.left.atCol,bump,e1_of_col u.root];simp
  have h₂ : col M r ≠ bump M (p+1) := by rw [u.colR,bump];simp
  have hz := e2_of_col u.colR
  have h0 : topped M (p+1) = false := by rw [topped,u.left.kids];simp [h₂]
  have hx := (unit_gt hd a).trans_eq ex
  have hg := (unit_gt hk x).trans_eq es
  have h3 : cnt M ρ p (p+1) = psi x (psi s (tower s (Om x) n) z) z := by
    rw [cnt,if_neg h₁,if_neg (by simp [h0]),(hc _ u.left.lt).1,oRhs,lv,u.left.kids,List.map_append,
      zero_prefix u.left.zeros,List.map_singleton,Lift.clean hz,hh,sumN_single hl]
    exact g.compress ho ho le_rfl hg
  rw [(hc _ (by have := u.left.lt;omega : p < M.length)).1,oRhs,hv,u.kids,
    List.map_cons,List.map_singleton,h3,u.erased,← List.singleton_append,sumN_snoc,sumN_single hl,
    add_z_right,sf_ot hl]
  exact g.compress ha ho hx.le hg

#print axioms value
end Double
end LinkFirst
end Ytosk.Inverse.Index

