import Inverse.Loads
/-! # Computing the row-one guard when copying markers with forests -/
namespace Ytosk.Inverse.Mountain
open T Levels Forest Graft Groups
open Stack (Tree Roots)
open Badge (Layout Reading Floor)
open Woods (list mem sorted Ground)
variable {P A N M Q R : Mat} {d r i j p n s k : Nat} {x y a b c : T} {ρ : Valn}
variable {L S : Cargo}

open Classical in
noncomputable def printCol (N : Mat) (p i j : Nat) :=
  (entry N 0 i+j,entry N 1 i+(if TRIO.le1 N p i then j else 0),entry N 2 i)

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

theorem no_guard (he : N = A ++ liftBy (d+1) M ++ R) (hm : SInvX M)
    (hp : p < A.length) (hi : A.length ≤ i) (hl : i < A.length+M.length) :
    ¬ TRIO.le1 N p i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro ⟨hp',hi',ha⟩
    cases ha with
    | refl => omega
    | @tail m _ ha hh =>
      have hv := (par1_iff _ hi').mpr hh
      have hx : entry N 1 i ≠ 0 := by rw [entry_eq];exact (Nat.zero_le _ |>.trans_lt hh.2.2.2.1).ne'
      have hj : i < (slice d A M).length := by rw [slice_length];exact hl
      have hh' : N.take (slice d A M).length = slice d A M := by
        rw [he,slice_shift,lift_shift,List.take_left]
      rw [← par_take _ _ _ hj,hh',slice] at hv
      rw [← entry_take _ _ hj,hh',slice] at hx
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
      have hn : l < (liftBy d M).length := by rw [lift_length];omega
      have ht : entry (liftBy d M) 1 l ≠ 0 := by rwa [← p1 (P := A) hn]
      obtain ⟨w,hw⟩ := (weak d hm).exists1 l hn ht
      have hu : par (graft A (liftBy d M)) 1 (A.length+l) = some (A.length+w) :=
        (Graft.par1 hn).mpr hw
      rw [hu] at hv
      have := Option.some.inj hv
      have := hh.2.2.1
      exact ih m (by omega) (by omega) (by omega) ⟨hp',hh.1,ha⟩

theorem copy_ground (he : N = A ++ liftBy (d+1) M ++ R) (hm : SInvX M)
    (hp : p < A.length) (j : Nat) :
    Copies N p A.length j (liftBy (d+1) M) (liftBy (d+1+j) M) := by
  refine ⟨by simp [lift_length],?_⟩
  intro k hk
  have hk' : k < M.length := by rwa [lift_length] at hk
  have hg := no_guard he hm hp (i := A.length+k) (by omega) (by omega)
  have hc : col N (A.length+k) = col (liftBy (d+1) M) k := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hk,List.take_left]
  rw [printCol,if_neg hg,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  simp [lift_shift,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hk',Nat.add_assoc]

def Above (N : Mat) (p i d : Nat) :=
  p < i ∧ ∀ l, p < l → l < i → d ≤ entry N 0 l

theorem above_tag (h : Above N p i (d+1)) (he : col N p = (d,r,0))
    (hc : col N i = (d+1,r+1,1)) : par N 1 i = some p := by
  have h0 : par N 0 i = some p := by
    rw [par0_spec,e0_of_col he,e0_of_col hc]
    exact ⟨h.1,by omega,h.2⟩
  rw [par,h0,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he,e1_of_col hc];omega)]

theorem above_append (he : N = A ++ M ++ R) (h : Above N p A.length d)
    (hf : Floor d M) : Above N p (A++M).length d := by
  have := h.1
  rw [List.length_append]
  refine ⟨by omega,?_⟩
  intro i hi hl
  rcases lt_or_ge i A.length with hh|hh
  · exact h.2 i hi hh
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hh
  have hv := Blocks.col_right A (M++R) i
  rw [← col_take (M++R) (show i < M.length by omega),List.take_left] at hv
  rw [he,List.append_assoc,e0_of_col hv]
  exact hf (by omega)

theorem box_floor (d r : Nat) (M : Mat) : Floor d (box d r M) := by
  rintro (_|i) hi
  · exact le_rfl
  change d ≤ entry (liftBy (d+1) M) 0 i
  rw [lift_entry _ (by rw [← lift_length (d+1) M];exact Nat.lt_of_succ_lt_succ hi)];omega

theorem copy_row (he : N = A ++ row (d+1) r L ++ R) (hs : Sound L)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (row (d+1) r L) (row (d+1+j) (r+j) L) := by
  induction L generalizing A with
  | nil => exact ⟨rfl,fun _ hh => by contradiction⟩
  | cons m L ih =>
    obtain ⟨M,x⟩ := m
    let B := box (d+1) r M
    have he' : N = A ++ B ++ (row (d+1) r L ++ R) := by simp [he,B,row_cons]
    have hh : col N A.length = (d+1,r+1,1) := by
      rw [he',List.append_assoc];exact Blocks.col_right A (B++(row (d+1) r L ++ R)) 0
    have hl : A.length < N.length := by rw [he'];simp [B,box]
    have hg : TRIO.le1 N p A.length :=
      ⟨hp.1.trans hl,hl,.single ((par1_iff N hl).mp (above_tag hp hc hh))⟩
    rw [row_cons,row_cons]
    apply Copies.join
    · have h1 : Copies N p A.length j [(d+1,r+1,1)] [(d+1+j,r+j+1,1)] := by
        apply Copies.single
        rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
      have h2 := copy_ground (M := M) (d := d+1) (A := A ++ [(d+1,r+1,1)])
        (R := row (d+1) r L ++ R) (N := N) (p := p) (by simp [he',B,box])
        (Tower.inv (hs (M,x) List.mem_cons_self)) (by have := hp.1;simp;omega) j
      rw [List.length_append,show d+1+1+j = d+1+j+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (fun _ hh => hs _ (List.mem_cons_of_mem _ hh))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2


def unitRow (d r : Nat) (L : Cargo) := (d,r,0)::row (d+1) r L

def rises (d r : Nat) (L : Cargo) (n : Nat) :=
  (List.range n).flatMap fun j => unitRow (d+j) (r+j) L

theorem rises_next (d r : Nat) (L : Cargo) (n : Nat) :
    rises d r L (n+1) = unitRow d r L ++ rises (d+1) (r+1) L n := by
  simp [rises,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem rises_end (d r : Nat) (L : Cargo) (n : Nat) :
    rises d r L (n+1) = rises d r L n ++ unitRow (d+n) (r+n) L := by
  simp [rises,List.range_succ]

theorem expand_rises (A : Mat) (d r n : Nat) (hs : Sound L) :
    expand (A ++ unitRow d r L ++ [(d+1,r+1,1)]) n = A ++ rises d r L n := by
  let B := unitRow d r L
  let M := A ++ B
  let N := M ++ [(d+1,r+1,1)]
  have hl : M.length = A.length+B.length := List.length_append
  have hm : A.length < M.length := by rw [hl];simp [B,unitRow]
  have hn : N.length = M.length+1 := by simp [N]
  have he : N.length-1 = M.length := by omega
  have hd : col N A.length = (d,r,0) := by
    rw [← col_take _ hm,show N.take M.length = M from List.take_left]
    exact Blocks.col_right A B 0
  have hc : col N M.length = (d+1,r+1,1) := Blocks.col_right M [(d+1,r+1,1)] 0
  have hw : N = (A++[(d,r,0)]) ++ row (d+1) r L ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unitRow]
  have ha : Above N A.length (A++[(d,r,0)]).length (d+1) := by
    simp [Above];intro l h h';omega
  have hf : Floor (d+1) (row (d+1) r L) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r L (i := i))
  have hx := above_append hw ha (fun hi => hf hi)
  rw [show (A++[(d,r,0)] ++ row (d+1) r L) = M by simp [M,B,unitRow]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unitRow (d+j) (r+j) L := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]
    have h2 := copy_row hw hs hd ha j
    rw [List.length_append,show d+1+j = d+j+1 by omega] at h2
    have hg : Copies N A.length A.length j B (unitRow (d+j) (r+j) L) := h1.join h2
    apply List.ext_getElem (by simp [hg.1])
    intro k hk hk'
    have hh := hg.2 k (by simpa using hk)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unitRow (d+j) (r+j) L)[k] = printCol N A.length (A.length+k) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+k)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,rises,hl]

#print axioms expand_rises
end Ytosk.Inverse.Mountain
