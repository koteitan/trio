import Inverse.LinkRun

/-! # Copying two rows at different rates, with embedded forests -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

namespace LinkCell
variable {m t q : Nat} {ρ : Valn}

open Mountain (Above above_append above_tag box box_floor row_cons no_guard)
variable {A R : Mat}

open Classical in
noncomputable def printCol (N : Mat) (p i j : Nat) :=
  (entry N 0 i+j*2,entry N 1 i+(if TRIO.le1 N p i then j else 0),entry N 2 i)

def Copies (N : Mat) (p i j : Nat) (M U : Mat) :=
  U.length = M.length ∧ ∀ k, k < M.length → col U k = printCol N p (i+k) j

theorem Copies.join (h : Copies N p i j M A) (g : Copies N p (i+M.length) j Q R) :
    Copies N p i j (M++Q) (A++R) := by
  refine ⟨by rw [List.length_append,List.length_append,h.1,g.1],?_⟩
  intro k hk
  by_cases hl : k < M.length
  · rw [← col_take _ (show k < A.length by rw [h.1];exact hl),List.take_left,h.2 k hl]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
  rw [List.length_append] at hk
  rw [← h.1,Blocks.col_right,h.1,← Nat.add_assoc]
  exact g.2 _ (by omega)

theorem Copies.single {c u : Nat × Nat × Nat} (he : u = printCol N p i j) :
    Copies N p i j [c] [u] := by
  exact ⟨rfl,fun k hk => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk);exact he⟩

theorem copy_ground (he : N = A ++ liftBy (d+1) M ++ R) (hm : SInvX M)
    (hp : p < A.length) (j : Nat) :
    Copies N p A.length j (liftBy (d+1) M) (liftBy (d+1+j*2) M) := by
  refine ⟨by simp [lift_length],?_⟩
  intro k hk
  have hk' : k < M.length := by rwa [lift_length] at hk
  have hg := no_guard he hm hp (i := A.length+k) (by omega) (by omega)
  have hc : col N (A.length+k) = col (liftBy (d+1) M) k := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hk,List.take_left]
  rw [printCol,if_neg hg,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  simp [lift_shift,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hk',Nat.add_assoc]


structure Anchor (N : Mat) (p q d r : Nat) : Prop where
  root : col N p = (d,r,0)
  tag : col N q = (d+1,r+1,1)
  above : Above N p q (d+1)

theorem Anchor.north (h : Anchor N p q d r) : par N 0 q = some p := by
  rw [par0_spec,e0_of_col h.root,e0_of_col h.tag]
  exact ⟨h.above.1,by omega,h.above.2⟩

theorem Anchor.through (h : Anchor N p q d r) (hp : Above N q i (d+2))
    (hh : col N i = (d+2,r+1,t)) : par N 1 i = some p := by
  have h₀ : par N 0 i = some q := by
    rw [par0_spec,e0_of_col hh,e0_of_col h.tag]
    exact ⟨hp.1,by omega,hp.2⟩
  rw [par,h₀,climb,e1_of_col hh,e1_of_col h.tag,if_neg (by simp),h.north]
  cases i with
  | zero => exact (Nat.not_lt_zero _ hp.1).elim
  | succ => rw [climb,e1_of_col h.root,if_pos (by simp)]

theorem copy_row (he : N = A ++ Mountain.row (d+2) r L ++ R) (hs : Sound L)
    (hc : Anchor N p q d r) (hp : Above N q A.length (d+2)) (j : Nat) :
    Copies N p A.length j (Mountain.row (d+2) r L) (Mountain.row (d+2+j*2) (r+j) L) := by
  induction L generalizing A with
  | nil => exact ⟨rfl,fun _ hh => by contradiction⟩
  | cons m L ih =>
    obtain ⟨M,x⟩ := m
    let B := box (d+2) r M
    have he' : N = A ++ B ++ (Mountain.row (d+2) r L ++ R) := by simp [he,B,row_cons]
    have hh : col N A.length = (d+2,r+1,1) := by
      rw [he',List.append_assoc];exact Blocks.col_right A (B++(Mountain.row (d+2) r L ++ R)) 0
    have hl : A.length < N.length := by rw [he'];simp [B,box]
    have hg : TRIO.le1 N p A.length :=
      ⟨hc.above.1.trans (hp.1.trans hl),hl,.single ((par1_iff N hl).mp (hc.through hp hh))⟩
    rw [row_cons,row_cons]
    apply Copies.join
    · have h1 : Copies N p A.length j [(d+2,r+1,1)] [(d+2+j*2,r+j+1,1)] := by
        apply Copies.single
        rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
      have h2 := copy_ground (M := M) (d := d+2) (A := A ++ [(d+2,r+1,1)])
        (R := Mountain.row (d+2) r L ++ R) (N := N) (p := p) (by simp [he',B,box])
        (Tower.inv (hs (M,x) List.mem_cons_self)) (by have := hp.1;have := hc.above.1;simp;omega) j
      rw [List.length_append,show d+2+1+j*2 = d+2+j*2+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (fun _ hh => hs _ (List.mem_cons_of_mem _ hh))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2



theorem as_row (d r : Nat) (L : List (Mat × T)) : band d (r+1) L = Mountain.row d r L := by
  simp [band,Mountain.row,box,lift_shift]

theorem copy_tag (he : N = A ++ tailBlock j L ++ R) (hs : Sound L)
    (hc : col N p = (j*2,j,0)) (hp : Above N p A.length (j*2+1)) (m : Nat) :
    Copies N p A.length m (tailBlock j L) (tailBlock (j+m) L) ∧ Anchor N p A.length (j*2) j := by
  have hh : col N A.length = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right A (tailBlock j L ++ R) 0
  have hl : A.length < N.length := by simp [he,tailBlock]
  have ha : Anchor N p A.length (j*2) j := ⟨hc,hh,hp⟩
  have hg : TRIO.le1 N p A.length :=
    ⟨hp.1.trans hl,hl,.single ((par1_iff N hl).mp (above_tag hp hc hh))⟩
  refine ⟨?_,ha⟩
  have h₁ : Copies N p A.length m [(j*2+1,j+1,1)] [((j+m)*2+1,j+m+1,1)] := by
    apply Copies.single
    rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
  have h₂ := copy_row (A := A ++ [(j*2+1,j+1,1)]) (R := R)
    (by simp [he,tailBlock,as_row]) hs ha (by simp [Above];intros;omega) m
  rw [List.length_append,show j*2+2+m*2 = (j+m)*2+2 by omega] at h₂
  rw [tailBlock,tailBlock,as_row,as_row];exact h₁.join h₂


theorem after (he : N = A ++ tailBlock j L ++ R) :
    Above N A.length (A ++ tailBlock j L).length (j*2+2) := by
  rw [List.length_append,tailBlock,List.length_cons]
  refine ⟨by omega,?_⟩
  intro i hi hi'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have hl : i < (tailBlock j L).length := Nat.lt_of_add_lt_add_left hi'
  rw [he,List.append_assoc,Blocks.ent_right,← entry_take _ _ hl,List.take_left]
  cases i with
  | zero => omega
  | succ => exact band_min (Nat.lt_of_succ_lt_succ hl)

theorem copy_rail (he : N = A ++ rail (j*2+2) (j+1) (n+1) ++ tailBlock j L ++ R)
    (ha : Anchor N p q (j*2) j) (hp : Above N q A.length (j*2+2)) (m : Nat) :
    Copies N p A.length m (rail (j*2+2) (j+1) (n+1)) (rail ((j+m)*2+2) (j+m+1) (n+1)) := by
  have h : Rail N A.length (j*2+2) j n := railway (Q := tailBlock j L ++ R)
    (by rw [he,List.append_assoc]) (fun _ => Nat.le_succ _)
  have hf := ha.through hp (h.atCol 0 (Nat.zero_le _))
  refine ⟨by simp,?_⟩
  intro i hi
  rw [rail_len] at hi
  have hu := h.atCol i (Nat.le_of_lt_succ hi)
  have hl := h.len
  have hg : TRIO.le1 N p (A.length+i) :=
    ⟨by have := ha.above.1;have := hp.1;omega,by omega,.single ((par1_iff _ (by omega)).mp
      (h.first hf (Nat.le_of_lt_succ hi)))⟩
  rw [rail_col hi,printCol,if_pos hg,e0_of_col hu,e1_of_col hu,e2_of_col hu]
  simp;omega

theorem last_col (j n : Nat) (L K : List (Mat × T)) (P : Mat)
    (hs : Sound L) (ht : Sound K) (m : Nat) :
    let B := chunk j n L K
    let N := P ++ B ++ [(j*2+2,j+1,1)]
    par N 1 (P ++ B).length = some P.length ∧
      Copies N P.length P.length m B (chunk (j+m) n L K) := by
  intro B N
  let R := [(j*2+2,j+1,1)]
  let A := P ++ [(j*2,j,0)]
  let H := A ++ tailBlock j L
  let U := rail (j*2+2) (j+1) (n+1)
  let G := H ++ U
  have hG : G ++ tailBlock j K = P ++ B := by simp [G,H,U,A,B,chunk,part_eq]
  have he : N = G ++ tailBlock j K ++ R := by rw [hG]
  have hh : N = H ++ U ++ tailBlock j K ++ R := he
  have hf : N = A ++ tailBlock j L ++ (U ++ tailBlock j K ++ R) := by
    simp only [hh,H,List.append_assoc]
  have hc : col N P.length = (j*2,j,0) := by
    rw [hf,show A = P ++ [(j*2,j,0)] from rfl,List.append_assoc,List.append_assoc]
    exact Blocks.col_right P _ 0
  have hA : Above N P.length A.length (j*2+1) := by simp [A,Above];intros;omega
  obtain ⟨hL,h₁⟩ := copy_tag hf hs hc hA m
  have hU := copy_rail hh h₁ (after hf) m
  have hH := above_append hf hA (by
    rintro (_|i) hi
    · exact le_rfl
    exact Nat.le_of_succ_le (band_min (Nat.lt_of_succ_lt_succ hi)))
  have hG' : Above N P.length G.length (j*2+1) :=
    above_append (R := tailBlock j K ++ R) (M := U) (by rw [hh,List.append_assoc]) hH
      (by intro i hi;rw [e0_of_col (rail_col (show i < n+1 from by simpa [U] using hi))];omega)
  obtain ⟨hK,h₂⟩ := copy_tag he ht hc hG' m
  have hl : P.length < N.length := by simp [N]
  have h0 : Copies N P.length P.length m [(j*2,j,0)] [((j+m)*2,j+m,0)] := by
    apply Copies.single
    rw [printCol,if_pos (TRIO.le1_refl hl),e0_of_col hc,e1_of_col hc,e2_of_col hc];simp;omega
  have h₀ := after he
  rw [hG] at h₀
  refine ⟨h₂.through h₀ (Blocks.col_right _ [(j*2+2,j+1,1)] 0),?_⟩
  rw [show A = P ++ [(j*2,j,0)] from rfl,List.length_append] at hL
  simp only [G,H,A,List.length_append,U] at hU hK
  have hv := ((h0.join hL).join (by rw [List.length_append,← Nat.add_assoc];exact hU :
    Copies N P.length (P.length+([(j*2,j,0)] ++ tailBlock j L).length) m U _))
  have hw := hv.join (by simp only [List.length_append,← Nat.add_assoc];exact hK :
    Copies N P.length (P.length+(([(j*2,j,0)] ++ tailBlock j L) ++ U).length) m (tailBlock j K) _)
  simpa only [B,chunk,part_eq,List.singleton_append] using hw


theorem expand_chunk (P : Mat) (hs : Sound L) (ht : Sound K) (j n k : Nat) :
    expand (P ++ chunk j n L K ++ [(j*2+2,j+1,1)]) k = P ++ runs j n L K k := by
  let B := chunk j n L K
  let N := P ++ B ++ [(j*2+2,j+1,1)]
  have hc : col N (P++B).length = (j*2+2,j+1,1) := Blocks.col_right _ _ 0
  have hd : col N P.length = (j*2,j,0) := by
    rw [show N = P ++ (B ++ [(j*2+2,j+1,1)]) from List.append_assoc ..]
    simp only [B,chunk,List.append_assoc,part_eq]
    exact Blocks.col_right P _ 0
  have he : N.length-1 = (P++B).length := by simp [N]
  have hy : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = (P++B) ++ [(j*2+2,j+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    have hv : par N 1 (P++B).length = some P.length := (last_col j n L K P hs ht 0).1
    rw [hy,he,par,hv,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (m : Nat) : TRIO.gcopy N P.length B.length 2 1 m = chunk (j+m) n L K := by
    have hu : Copies N P.length P.length m B (chunk (j+m) n L K) := (last_col j n L K P hs ht m).2
    apply List.ext_getElem (by simp [hu.1])
    intro i hi hi'
    have hh := hu.2 i (by simpa using hi)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (chunk (j+m) n L K)[i] = printCol N P.length (P.length+i) m from hh,printCol]
    by_cases hy : TRIO.le1 N P.length (P.length+i)
    · rw [if_pos (by simpa using hy),if_pos hy]
    rw [if_neg (by simpa using hy),if_neg hy]
  change expand N k = _
  rw [expand_eq_gexp _ k (by simp [N,B,chunk];omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,hy,he]
  have hz : N.take P.length = P := by simp [N,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,runs]

#print axioms expand_chunk
end LinkCell
end Ytosk.Inverse.Index
