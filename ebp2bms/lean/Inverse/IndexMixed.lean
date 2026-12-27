import Inverse.IndexBandPrefix

/-! # A second marker carrying a smaller last add unit -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k : Nat} {K : List (Mat × T)} {x : T}

structure Mixed (M : Mat) (p r t j n : Nat) (L K : List (Mat × T)) (ρ : Valn) : Prop where
  root : col M p = (j*2,j,0)
  kids : children M p = [p+1,t]
  left : Tag M p (p+1) j L ρ [r]
  right : Tag M p t j K ρ []
  track : Rail M r (j*2+2) j n
  endAt : t = r+n+1
  base : par M 0 r = some (p+1)

theorem make_mixed (he : M = P ++ block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K)
    (ht : Sound L) (htk : Sound K) (hc : Cons M ρ) :
    ∃ r t, Mixed M P.length r t j n L K ρ := by
  let p := P.length
  let R := P ++ block j L
  let U := rail (j*2+2) (j+1) (n+1)
  let r := R.length
  let t := (R ++ U).length
  have hl : r = p+1+1+(pieces L).length := by
    simp [r,R,p,block_len,Layers.size,span];omega
  have he' : t = r+n+1 := by simp [t,U,r,Nat.add_assoc]
  have hm : M.length = t+1+(pieces K).length := by
    change M = R ++ U ++ tailBlock j K at he
    rw [he,List.length_append,tailBlock,List.length_cons,band_length];unfold t;omega
  have hp : col M p = (j*2,j,0) := by
    simp only [he,List.append_assoc,part_eq];exact Blocks.col_right P _ 0
  have hq : col M (p+1) = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc,List.append_assoc,part_eq,Blocks.col_right];rfl
  have ht' : col M t = (j*2+1,j+1,1) := by
    rw [he];exact Blocks.col_right (R++U) (tailBlock j K) 0
  have h : Rail M r (j*2+2) j n := by
    exact railway (Q := tailBlock j K) he (by intro;rw [e0_of_col
      (show col (tailBlock j K) 0 = (j*2+1,j+1,1) from rfl)];omega)
  have hu : col M r = (j*2+2,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have hv : BandView M (p+1+1) (j*2+2) (j+1) L ρ := by
    let A := P ++ [(j*2,j,0)]
    rw [show p+1 = A.length by simp [A,p]]
    refine band_after (Q := U ++ tailBlock j K) ?_ ht hc ?_
    · simp [A,he,part_eq,tailBlock,U]
    intro
    unfold U
    rw [rail_head];rfl
  have hw : BandView M (t+1) (j*2+2) (j+1) K ρ :=
    band_after (P := R ++ U) (Q := []) (by rw [List.append_nil];exact he) htk hc (by simp)
  have hg (i : Nat) (hi : r < i) (hi' : i < t) : j*2+2 < entry M 0 i := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [e0_of_col (h.atCol k (by omega))];omega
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
    ⟨by omega,ht',hf _ (by simp [hk]) ht',hw,by rw [List.append_nil,h2],.inl rfl⟩,h,he',?_⟩
  exact (mem_children_iff.mp (by rw [h1];simp : r ∈ children M (p+1))).2

namespace Mixed
variable (u : Mixed M p r t j n L K ρ)
include u

theorem first : par M 1 r = some p := by
  have h0 : col M r = (j*2+2,j+1,0) := u.track.atCol 0 (Nat.zero_le _)
  have hp := (mem_children_iff.mp (show p+1 ∈ children M p by rw [u.kids];simp)).2
  have hr := par_lt _ _ _ _ u.base
  rw [par,u.base,climb,e1_of_col h0,e1_of_col u.left.atCol,if_neg (by simp),hp]
  cases r with
  | zero => omega
  | succ => rw [climb,e1_of_col u.root,if_pos (by simp)]

theorem last_upgrade : upg M (r+n) = some t := by
  have := u.right.lt
  have he := u.endAt
  rw [upg,e1_of_col (u.track.atCol _ le_rfl),e2_of_col (u.track.atCol _ le_rfl),
    if_neg (by omega),u.track.first u.first le_rfl,← he]
  simp [e0_of_col u.root,e2_of_col u.root,u.right.parent,u.right.atCol]

theorem early_upgrade (hi : i < n) : upg M (r+i) = some (p+1) := by
  have h := u.track
  have he := h.atCol (i+1) hi
  rw [← Nat.add_assoc] at he
  rw [upg,e1_of_col (h.atCol i hi.le),e2_of_col (h.atCol i hi.le),if_neg (by have := h.len;omega),
    h.first u.first hi.le]
  simp only [e0_of_col u.root,e2_of_col u.root]
  rw [if_neg (by simp [he]),h.skip _ hi.le,u.base,climb]
  · simp [u.left.parent,u.left.atCol,e0_of_col u.left.atCol,e0_of_col he]
    omega
  intro t ht
  simp [h.atCol _ ht.le]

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
    (hk : Placed 0 K) (es : add a (unit L) = s) (ex : add a (unit K) = x) (g : Gap s (tower s (Om x) n)) :
    ρ.o p = psi a (psi s (tower s (Om x) n) z) z := by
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
  have vs (i : Nat) (hi : i ≤ n) : ρ.v (r+i) = if i = n then x else s := by
    rw [(hc _ (by have := h.len;omega : r+i < M.length)).2,vRhs,
      e1_of_col (h.atCol i hi),e2_of_col (h.atCol i hi),if_neg (Nat.succ_ne_zero _),if_pos rfl,
      h.first u.first hi,vOpt,hv]
    rcases hi.eq_or_lt with rfl|hi
    · simp only [u.last_upgrade,rv,ht',ex,sf_ot hs',if_true]
    simp only [u.early_upgrade hi,lv,ht,es,sf_ot hs,if_neg hi.ne]
  have hj : isOT (psi s (tower s (Om x) n) z) = true := (isOT_psi_iff.mp g.ot).2.1
  have hb := (isOT_psi_iff.mp hj).2.1
  have hm : isOT (Om x) = true := tw_ot hs' 1
  have ho : ρ.o (r+n) = Om x := by
    rw [(hc _ h.len).1,oRhs,vs n le_rfl,if_pos rfl,h.leaf,List.map_nil,sumN_nil];exact sf_ot hm
  have hx := h.value hc (fun i hi => (vs i hi.le).trans (if_neg hi.ne)) ho hb
  have h₁ : col M (p+1) ≠ bump M p := by rw [u.left.atCol,bump,e1_of_col u.root];simp
  have h₂ : col M r ≠ bump M (p+1) := by
    rw [show col M r = (j*2+2,j+1,0) from h.atCol 0 (Nat.zero_le _),bump];simp
  have hz : entry M 2 r = 0 := e2_of_col (h.atCol 0 (Nat.zero_le _))
  have hh : topped M (p+1) = false := by rw [topped,u.left.kids];simp [h₂]
  have hh' : cnt M ρ p (p+1) = psi s (tower s (Om x) n) z := by
    rw [cnt,if_neg h₁,if_neg (by simp [hh]),(hc _ u.left.lt).1,oRhs,lv,u.left.kids,List.map_append,
      zero_prefix u.left.zeros,List.map_singleton,cnt,if_neg h₂,if_neg (fun h => noUpgrade hz h.1),
      hx,sumN_single hb]
    exact sf_ot hj
  rw [(hc _ (by have := u.left.lt;omega : p < M.length)).1,oRhs,hv,u.kids,
    List.map_cons,List.map_singleton,hh',u.erased,← List.singleton_append,sumN_snoc,sumN_single hj,
    add_z_right,sf_ot hj]
  exact sf_ot (g.valid ha)

#print axioms value
end Mixed
end Ytosk.Inverse.Index
