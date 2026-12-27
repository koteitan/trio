import Inverse.SuccStop

/-! # Repeating the final limit-index marker after a run of copies -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)
open Groups Layers
open Third (offset span)
variable {L K : List (Mat × T)}

structure Duplicate (M : Mat) (p r t j n m : Nat) (L K : List (Mat × T)) (ρ : Valn) : Prop where
  root : col M p = (j*2,j,0)
  kids : children M p = [p+1,t]
  left : Tag M p (p+1) j L ρ [r]
  right : Tag M p t j K ρ []
  track : Train M r (j*2+2) (j+1) n m t
  endAt : t = r+(n+2)*(m+1)+1
  finalCol : col M (t-1) = (j*2+2+(n+2)*(m+1),j+1,0)
  base : par M 0 r = some (p+1)

theorem make_duplicate (he : M = P ++ block j L ++ tipped (j*2+2) (j+1) n (m+1) ++ tailBlock j K)
    (ht : Sound L) (htk : Sound K) (hc : Cons M ρ) :
    ∃ r t, Duplicate M P.length r t j n m L K ρ := by
  let p := P.length
  let R := P ++ block j L
  let U := tipped (j*2+2) (j+1) n (m+1)
  let r := R.length
  let t := (R ++ U).length
  have hl : r = p+1+1+(pieces L).length := by
    simp [r,R,p,block_len,Layers.size,span];omega
  have he' : t = r+(n+2)*(m+1)+1 := by simp [t,U,r,tipped,Nat.add_assoc]
  have hm : M.length = t+1+(pieces K).length := by
    change M = R ++ U ++ tailBlock j K at he
    rw [he,List.length_append,tailBlock,List.length_cons,band_length];unfold t;omega
  have hp : col M p = (j*2,j,0) := by
    simp only [he,List.append_assoc,part_eq];exact Blocks.col_right P _ 0
  have hq : col M (p+1) = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc,List.append_assoc,part_eq,Blocks.col_right];rfl
  have ht' : col M t = (j*2+1,j+1,1) := by
    rw [he];exact Blocks.col_right (R++U) (tailBlock j K) 0
  have h : Train M r (j*2+2) (j+1) n m t := by
    rw [he']
    exact stopped he (by rw [e0_of_col (show col (tailBlock j K) 0 = (j*2+1,j+1,1) from rfl)];omega)
  have hu : col M r = (j*2+2,j+1,0) := h.root
  have hend : col M (t-1) = (j*2+2+(n+2)*(m+1),j+1,0) := by
    have heq : t-1 = (P ++ block j L ++ train (j*2+2) (j+1) n (m+1)).length := by
      rw [he',List.length_append,train_len,Nat.add_sub_cancel]
    rw [heq,he,tipped,← List.append_assoc,List.append_assoc]
    exact Blocks.col_right _ _ 0
  have hv : BandView M (p+1+1) (j*2+2) (j+1) L ρ := by
    let A := P ++ [(j*2,j,0)]
    rw [show p+1 = A.length by simp [A,p]]
    refine band_after (Q := U ++ tailBlock j K) ?_ ht hc ?_
    · simp [A,he,part_eq,tailBlock,U]
    intro
    unfold U
    rw [tipped_next];rfl
  have hw : BandView M (t+1) (j*2+2) (j+1) K ρ :=
    band_after (P := R ++ U) (Q := []) (by rw [List.append_nil];exact he) htk hc (by simp)
  have hg (i : Nat) (hi : r < i) (hi' : i < t) : j*2+2 < entry M 0 i := by
    rw [h.level hi.le hi'];omega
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
  refine ⟨r,t,hp,hk,⟨by omega,hq,hf (p+1) (by simp [hk]) hq,hv,h1,.inr ⟨r,rfl,e2_of_col hu⟩⟩,
    ⟨by omega,ht',hf _ (by simp [hk]) ht',hw,by rw [List.append_nil,h2],.inl rfl⟩,h,he',hend,?_⟩
  exact (mem_children_iff.mp (by rw [h1];simp : r ∈ children M (p+1))).2

namespace Duplicate
variable (u : Duplicate M p r t j n m L K ρ)
include u

theorem first : par M 1 r = some p := by
  have h0 : col M r = (j*2+2,j+1,0) := u.track.root
  have hp := (mem_children_iff.mp (show p+1 ∈ children M p by rw [u.kids];simp)).2
  have hr := par_lt _ _ _ _ u.base
  rw [par,u.base,climb,e1_of_col h0,e1_of_col u.left.atCol,if_neg (by simp),hp]
  cases r with
  | zero => omega
  | succ => rw [climb,e1_of_col u.root,if_pos (by simp)]


theorem final_parent : par M 1 (t-1) = some p :=
  (u.track.end_parent u.endAt (e1_of_col u.finalCol)).trans u.first

theorem last_upgrade : upg M (t-1) = some t := by
  have := u.right.lt
  have he := u.endAt
  rw [upg,e1_of_col u.finalCol,e2_of_col u.finalCol,if_neg (by omega),u.final_parent,
    Nat.sub_add_cancel (by omega : 1 ≤ t)]
  simp [e0_of_col u.root,e2_of_col u.root,u.right.parent,u.right.atCol]

theorem early_upgrade : upg M r = some (p+1) := by
  have h := u.track
  have hl := h.size
  have ht := u.right.lt
  have hh := u.base
  have hn := par_lt _ _ _ _ hh
  have he : col M (r+1) = (j*2+2+1,j+1+1,0) := h.railAt (Nat.zero_le n)
  rw [upg,e1_of_col h.root,e2_of_col h.root,if_neg (by omega),u.first]
  simp only [e0_of_col u.root,e2_of_col u.root]
  rw [if_neg (by simp [he]),hh,climb]
  simp [u.left.parent,u.left.atCol,e0_of_col u.left.atCol,e0_of_col he]

theorem erased : cnt M ρ p t = z := by
  have hu : isUpg M t = true := by
    rw [isUpg,List.any_eq_true]
    exact ⟨_,List.mem_range.mpr (by have := u.right.lt;omega : t-1 < M.length),by simp [u.last_upgrade]⟩
  have ht : topped M t = true := by
    rw [topped,u.right.kids,List.append_nil]
    split
    · rfl
    rename_i he
    simp [u.right.bump (List.mem_of_getLast? he)]
  simp [cnt,hu,ht]

theorem leaf : children M (t-1) = [] := by
  apply children_eq_of (by simp)
  intro i
  simp only [List.not_mem_nil,iff_false]
  rintro ⟨hi,hp⟩
  have ht := u.endAt
  obtain ⟨hl,hv,hh⟩ := (par0_spec _).mp hp
  rw [e0_of_col u.finalCol] at hv
  rcases (show t ≤ i by omega).eq_or_lt with h|h
  · rw [← h,e0_of_col u.right.atCol] at hv;omega
  have := hh t (by omega) h
  rw [e0_of_col u.right.atCol] at this;omega

theorem value (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) (hd : Placed 0 L)
    (hk : Placed 0 K) (es : add a (unit L) = s) (ex : add a (unit K) = x)
    (g : Gap (succ s) (tower (succ s) (endValue s x n m) n)) :
    ρ.o p = psi a (tower (succ s) (endValue s x n m) (n+1)) z := by
  have h := u.track
  have hs : isOT s = true := es ▸ isOT_add ha (single hd).1
  have ht : last s = unit L := by
    obtain ⟨x,y,e⟩ := (single hd).2
    rw [← es,e,last_add]
  have lv := (u.left.subscript hc hv ha hd).trans es
  have rv := (u.right.subscript hc hv ha hk).trans ex
  have hs' : isOT x = true := ex ▸ isOT_add ha (single hk).1
  have ht' : last x = unit K := by
    obtain ⟨w,y,e⟩ := (single hk).2
    rw [← ex,e,last_add]
  have hl := u.right.lt
  have he := u.endAt
  have hl' := h.size
  have vs : ρ.v r = s := by
    rw [(hc _ (by omega : r < M.length)).2,vRhs,e1_of_col h.root,e2_of_col h.root,
      if_neg (by omega),if_pos rfl,u.first,vOpt,hv,u.early_upgrade]
    simp only [lv,ht,es,sf_ot hs]
  have vx : ρ.v (t-1) = x := by
    rw [(hc _ (by omega : t-1 < M.length)).2,vRhs,e1_of_col u.finalCol,e2_of_col u.finalCol,
      if_neg (by omega),if_pos rfl,u.final_parent,vOpt,hv,u.last_upgrade]
    simp only [rv,ht',ex,sf_ot hs']
  have ho : ρ.o (t-1) = Om x := by
    rw [(hc _ (by omega : t-1 < M.length)).1,oRhs,vx,u.leaf,List.map_nil,sumN_nil]
    exact sf_ot (isOT_om.mpr hs')
  have hsx : isOT (endValue s x n (m+1)) = true := by rw [end_step];exact g.valid hs
  have hx := h.end_read hc vs he (e2_of_col u.finalCol) ho hsx
  rw [end_step,tower] at hx hsx
  have h₁ : col M (p+1) ≠ bump M p := by rw [u.left.atCol,bump,e1_of_col u.root];simp
  have h₂ : col M r ≠ bump M (p+1) := by rw [h.root,bump];simp
  have hh : topped M (p+1) = false := by rw [topped,u.left.kids];simp [h₂]
  have hh' : cnt M ρ p (p+1) = psi s (tower (succ s) (endValue s x n m) (n+1)) z := by
    rw [cnt,if_neg h₁,if_neg (by simp [hh]),(hc _ u.left.lt).1,oRhs,lv,u.left.kids,List.map_append,
      zero_prefix u.left.zeros,List.map_singleton,Lift.clean (e2_of_col h.root),hx,sumN_single hsx]
    exact g.compress hs hs le_rfl (lt_succ_self _)
  rw [(hc _ (by have := u.left.lt;omega : p < M.length)).1,oRhs,hv,u.kids,
    List.map_cons,List.map_singleton,hh',u.erased,← List.singleton_append,sumN_snoc,
    tower,sumN_single hsx,add_z_right,sf_ot hsx]
  exact g.compress ha hs ((unit_gt hd a).le.trans_eq es) (lt_succ_self _)

#print axioms value
end Duplicate
end Ytosk.Inverse.Index.SuccTower
