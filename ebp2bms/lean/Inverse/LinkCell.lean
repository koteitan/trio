import Inverse.BandZero

/-! # A repeated marker followed by the next copy -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

namespace LinkCell
variable {q t : Nat} {ρ : Valn}

theorem merge (ha : isOT a = true) (hx : isOT x = true) (ha' : a < x) (hx' : x < s)
    (g : Gap s y) (g' : Gap s b) (hl : y < b) :
    sf (psi a (add (psi s y z) (psi x (psi s b z) z)) z) = psi a (psi s b z) z := by
  have ho : isOT (psi s y z) = true := (isOT_psi_iff.mp g.ot).2.1
  have hv := g'.valid hx
  have hu := isOT_add ho hv
  have hh : head (psi x (psi s b z) z) ≤ last (psi s y z) :=
    (psi_lt_psi.mpr (.inl hx')).le
  rw [add_eq_app_of_last ho hh] at hu ⊢
  have he : spArg a z (psi s y z) = psi s y z :=
    (psi.inj ((sf_psi_spArg ha ho).symm.trans (sf_ot (g.valid ha)))).2.1
  rw [sf_psi_spArg ha hu,spArg_app,he,← g'.compress ha hx ha'.le hx',sf_psi_spArg ha hv]
  have hm : psi a z z < psi x (psi s b z) z := psi_lt_psi.mpr (.inl ha')
  have hm' : psi s y z < psi s b z := psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)
  rw [spArg_cons,spArg_cons a z,step,if_pos ⟨hm',hm⟩,step,if_pos ⟨z_lt_psi _ _ _,hm⟩]

structure Cell (M : Mat) (p r t j n q : Nat) (L K : List (Mat × T)) (ρ : Valn) : Prop where
  root : col M p = (j*2,j,0)
  kids : children M p = [p+1,t]
  left : Tag M p (p+1) j L ρ [r]
  right : Tag M p t j K ρ [q]
  track : Rail M r (j*2+2) j n
  endAt : t = r+n+1
  next : col M q = (j*2+2,j+1,0)
  after : ∃ u, col M (q+1) = (j*2+3,j+2,u)
  room : q+1 < M.length
  base : par M 0 r = some (p+1)

theorem make_cell (he : M = P ++ block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K ++ N)
    (hn : Twin N (j+1) x s y)
    (ht : Sound L) (htk : Sound K) (hc : Cons M ρ) :
    ∃ r t, Cell M P.length r t j n (P ++ block j L ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j K).length L K ρ := by
  let p := P.length
  let R := P ++ block j L
  let U := rail (j*2+2) (j+1) (n+1)
  let r := R.length
  let t := (R ++ U).length
  have hl : r = p+1+1+(pieces L).length := by
    simp [r,R,p,block_len,Layers.size,span];omega
  have he' : t = r+n+1 := by simp [t,U,r,Nat.add_assoc]
  let B := R ++ U ++ tailBlock j K
  let q := B.length
  have hq' : q = t+1+(pieces K).length := by
    simp only [q,B,t,List.length_append,tailBlock,List.length_cons,band_length];omega
  have hm : M.length = q + N.length := by change M = B ++ N at he;rw [he,List.length_append]
  have hnn := hn.len
  have hnext : col M q = (j*2+2,j+1,0) := by
    rw [he];exact (Blocks.col_right B N 0).trans (by rw [hn.root];congr 1;omega)
  have hafter : ∃ u, col M (q+1) = (j*2+3,j+2,u) := by
    obtain ⟨u,hu⟩ := hn.next
    refine ⟨u,?_⟩
    rw [he,Blocks.col_right,hu];congr 1;omega
  have hnorth (i : Nat) (hh : q < i) (hl : i < M.length) : j*2+2 < entry M 0 i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh.le
    rw [he,Blocks.ent_right]
    exact lt_of_le_of_lt (by omega : j*2+2 ≤ (j+1)*2) (hn.later (by omega) (by omega))
  have hh : M = R ++ U ++ (tailBlock j K ++ N) := by rw [← List.append_assoc];exact he
  have hp : col M p = (j*2,j,0) := by
    simp only [he,List.append_assoc,part_eq];exact Blocks.col_right P _ 0
  have hq : col M (p+1) = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc,List.append_assoc,List.append_assoc,part_eq,Blocks.col_right];rfl
  have ht' : col M t = (j*2+1,j+1,1) := by
    rw [hh];exact Blocks.col_right (R++U) (tailBlock j K ++ N) 0
  have h : Rail M r (j*2+2) j n := by
    exact railway (Q := tailBlock j K ++ N) hh (by intro;rw [e0_of_col
      (show col (tailBlock j K ++ N) 0 = (j*2+1,j+1,1) from rfl)];omega)
  have hu : col M r = (j*2+2,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have hv : BandView M (p+1+1) (j*2+2) (j+1) L ρ := by
    let A := P ++ [(j*2,j,0)]
    rw [show p+1 = A.length by simp [A,p]]
    refine band_after (Q := U ++ tailBlock j K ++ N) ?_ ht hc ?_
    · simp [A,he,part_eq,tailBlock,U]
    intro
    unfold U
    rw [rail_head];rfl
  have hw : BandView M (t+1) (j*2+2) (j+1) K ρ :=
    band_after (P := R ++ U) (Q := N) he htk hc (by intro; rw [e0_of_col hn.root];omega)
  have past (i : Nat) (hi : t < i) (hl : i < M.length) : j*2+2 ≤ entry M 0 i := by
    rcases lt_trichotomy i q with h|rfl|h
    · exact hw.past _ hi (by omega)
    · exact (e0_of_col hnext).symm.le
    exact (hnorth i h hl).le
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
    exact Nat.le_of_succ_le (past _ hh hi')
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
      have := past i h' hi';omega
    rintro (rfl|rfl)
    · exact ⟨by omega,by omega,e0_of_col hq⟩
    exact ⟨by omega,by omega,e0_of_col ht'⟩
  have hf (i : Nat) (hi : i ∈ children M p) (hc : col M i = (j*2+1,j+1,1)) :
      par M 1 i = some p := by
    rw [par,(mem_children_iff.mp hi).2,climb,if_pos (by simp [e1_of_col hp,e1_of_col hc])]
  have h1 := tag_kids hv hq hl (show r ≤ t by omega) (by omega)
    (fun _ => by rw [e0_of_col ht'];omega) (fun _ => e0_of_col hu) hg
  rw [if_pos (by omega)] at h1
  have h2 := tag_kids hw ht' hq' (by omega : q ≤ M.length) le_rfl (by omega) (fun _ => e0_of_col hnext) hnorth
  rw [if_pos (by omega)] at h2
  refine ⟨r,t,hp,hk,⟨by omega,hq,hf (p+1) (by simp [hk]) hq,hv,h1,.inr ⟨r,rfl,e2_of_col hu⟩⟩,
    ⟨by omega,ht',hf _ (by simp [hk]) ht',hw,h2,.inr ⟨q,rfl,e2_of_col hnext⟩⟩,h,he',hnext,hafter,by change q+1 < _;omega,?_⟩
  exact (mem_children_iff.mp (by rw [h1];simp : r ∈ children M (p+1))).2

namespace Cell
variable (u : Cell M p r t j n q L K ρ)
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


theorem advance (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hk : Placed 0 K) : ρ.v q = add a (unit K) := by
  have hp := (mem_children_iff.mp (show q ∈ children M t by rw [u.right.kids];simp)).2
  have ht := (mem_children_iff.mp (show t ∈ children M p by rw [u.kids];simp)).2
  have hq : par M 1 q = some p := by
    rw [par,hp,climb,e1_of_col u.next,e1_of_col u.right.atCol,if_neg (by simp),ht]
    have hh := par_lt _ _ _ _ hp
    cases q with
    | zero => omega
    | succ => rw [climb,e1_of_col u.root,if_pos (by simp)]
  have hg : upg M q = some t := by
    obtain ⟨_,he⟩ := u.after
    rw [upg,e1_of_col u.next,e2_of_col u.next,if_neg (by have := u.room;omega),hq]
    simp only [e0_of_col u.root,e2_of_col u.root]
    rw [if_neg (by simp [he]),hp,climb]
    simp [u.right.parent,u.right.atCol,e0_of_col u.right.atCol,e0_of_col he]
  have he : last (add a (unit K)) = unit K := by
    obtain ⟨x,y,e⟩ := (single hk).2
    rw [e,last_add]
  rw [(hc _ (by have := u.room;omega : q < M.length)).2,vRhs,e1_of_col u.next,e2_of_col u.next,
    if_neg (by omega),if_pos rfl,hq,vOpt,hv,hg]
  simp only [u.right.subscript hc hv ha hk,he,sf_ot (isOT_add ha (single hk).1)]


theorem value (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) (hd : Placed 0 L)
    (hk : Placed 0 K) (es : add a (unit L) = s) (ex : add a (unit K) = x) (g : Gap s (tower s (Om x) n))
    (gx : x < s) (gb : Gap s b) (hl : tower s (Om x) n < b)
    (hqval : ρ.o q = psi x (psi s b z) z) :
    ρ.o p = psi a (psi s b z) z := by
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
  have hz' := e2_of_col u.next
  have hn : topped M t = false := by rw [topped,u.right.kids];simp [u.next,bump]
  have hj' : col M t ≠ bump M p := by rw [u.right.atCol,bump,e1_of_col u.root];simp
  have hv' : cnt M ρ p t = psi x (psi s b z) z := by
    rw [cnt,if_neg hj',if_neg (by simp [hn]),(hc _ u.right.lt).1,oRhs,rv,u.right.kids,List.map_append,
      zero_prefix u.right.zeros,List.map_singleton,Lift.clean hz',hqval,sumN_single (gb.valid hs')]
    exact gb.compress hs' hs' le_rfl gx
  rw [(hc _ (by have := u.left.lt;omega : p < M.length)).1,oRhs,hv,u.kids,
    List.map_cons,List.map_singleton,hh',hv',← List.singleton_append,sumN_snoc,sumN_single hj,
    sf_ot (isOT_add hj (gb.valid hs'))]
  exact merge ha hs' ((unit_gt hk a).trans_eq ex) gx g gb hl

#print axioms advance
#print axioms value
end Cell
end LinkCell
end Ytosk.Inverse.Index
