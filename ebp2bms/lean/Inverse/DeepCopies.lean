import Inverse.DeepBounds
import Ytosk.V3S1T0

/-! # Copying a row of markers with nested arguments -/
namespace Ytosk.Inverse.Deep
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Mountain (Copies Above above_tag above_append printCol box_floor row_cons unitRow rises row_floor)
open Groups (lift_length)
variable {j p : Nat}

theorem one_ancestor (he : N = A ++ M ++ R) (hf : Layout d M) (hs : Small d (r+1) M)
    (hi : A.length ≤ i) (hl : i < A.length+M.length) :
    ∃ t, A.length ≤ t ∧ Anc0 N t i ∧ entry N 1 t < r+1 := by
  have hc {j : Nat} (hj : j < M.length) : col N (A.length+j) = col M j := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hj,List.take_left]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rcases (hf.lower (show i < M.length by omega)).eq_or_lt with hh|hh
    · exact ⟨_,by omega,.refl _,by rw [e1_of_col (hc (by omega))];exact (hs _ (by omega) hh.symm).1⟩
    have hm : M ≠ [] := by intro he;rw [he] at hl;simp at hl
    have hu : entry N 0 A.length < entry N 0 (A.length+i) := by
      have hp := hc (List.length_pos_iff.mpr hm)
      rw [Nat.add_zero] at hp
      exact ((e0_of_col hp).trans (hf.head hm).1).trans_lt (hh.trans_eq (e0_of_col (hc (by omega))).symm)
    have hi : A.length < A.length+i := by
      by_contra! h;rw [show i = 0 by omega] at hu;simp at hu
    obtain ⟨j,hj⟩ := par0_exists ⟨_,hi,hu⟩
    obtain ⟨hv,_,hb⟩ := (par0_spec _).mp hj
    obtain ⟨t,ht,ha,ht'⟩ := ih _ hv (le_of_not_gt (fun h => hu.not_ge (hb _ h hi))) (by omega)
    exact ⟨t,ht,.step hj ha,ht'⟩

theorem active_pos (hp : r ≤ entry N 1 p) (ha : Relation.ReflTransGen (TRIO.nextrel1 N) p i) :
    r ≤ entry N 1 i := by
  induction ha with
  | refl => exact hp
  | tail _ hh ih =>
    rw [entry_eq] at ih ⊢
    exact ih.trans hh.2.2.2.1.le

theorem no_guard (he : N = A ++ M ++ R) (hf : Layout d M) (hs : Small d (r+1) M)
    (hp : p < A.length) (hv : r ≤ entry N 1 p) (hi : A.length ≤ i) (hl : i < A.length+M.length) :
    ¬ TRIO.le1 N p i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rintro ⟨hp',hi',ha⟩
    cases ha with
    | refl => omega
    | @tail m _ ha hh =>
      have hx := (par1_iff _ hi').mpr hh
      have hy := active_pos hv ha
      have hz : entry N 1 m < entry N 1 i := by rw [entry_eq,entry_eq];exact hh.2.2.2.1
      obtain ⟨t,ht,ht',hu⟩ := one_ancestor he hf hs hi hl
      obtain ⟨w,hw,hw',_⟩ := par1_near ht' (by intro h;subst t;omega) (by omega)
      rw [hx] at hw;cases hw
      have hn := par_lt _ _ _ _ hx
      exact ih _ hn (by omega) (by omega) ⟨hp',by omega,ha⟩

theorem copy_payload (he : N = A ++ liftBy (d+1) M ++ R)
    (hm : Body g wT 0 M x) (hx : x < cap s) (hv : s+1 ≤ entry N 1 p)
    (hp : p < A.length) (j : Nat) :
    Copies N p A.length j (liftBy (d+1) M) (liftBy (d+1+j) M) := by
  refine ⟨by simp [lift_length],?_⟩
  intro k hk
  have hk' : k < M.length := by rwa [lift_length] at hk
  obtain ⟨ht,hs,_⟩ := (hm.lift (d+1)).read hx
  have hg := no_guard he ht.shape hs hp hv (i := A.length+k) (by omega) (by omega)
  have hc : col N (A.length+k) = col (liftBy (d+1) M) k := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hk,List.take_left]
  rw [printCol,if_neg hg,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  simp [lift_shift,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hk',Nat.add_assoc]

theorem copy_row (he : N = A ++ row (d+1) (s+1) S ++ R) (hs : Bundle g s S)
    (hc : col N p = (d,s+1,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (row (d+1) (s+1) S) (row (d+1+j) (s+1+j) S) := by
  induction S generalizing A with
  | nil => exact ⟨rfl,fun _ hh => by contradiction⟩
  | cons m S ih =>
    obtain ⟨M,x⟩ := m
    let B := box (d+1) (s+1) M
    have he' : N = A ++ B ++ (row (d+1) (s+1) S ++ R) := by simp [he,B,row_cons]
    have hh : col N A.length = (d+1,s+2,1) := by
      rw [he',List.append_assoc];exact Blocks.col_right A (B++(row (d+1) (s+1) S ++ R)) 0
    have hl : A.length < N.length := by rw [he'];simp [B,box]
    have hg : TRIO.le1 N p A.length :=
      ⟨hp.1.trans hl,hl,.single ((par1_iff N hl).mp (above_tag hp hc hh))⟩
    rw [row_cons,row_cons]
    apply Copies.join
    · have h1 : Copies N p A.length j [(d+1,s+2,1)] [(d+1+j,s+1+j+1,1)] := by
        apply Copies.single
        rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
      have h2 := copy_payload (M := M) (d := d+1) (A := A ++ [(d+1,s+2,1)])
        (R := row (d+1) (s+1) S ++ R) (N := N) (p := p) (by simp [he',B,box])
        (hs.carry (M,x) List.mem_cons_self) (hs.small (M,x) List.mem_cons_self) (e1_of_col hc).symm.le (by have := hp.1;simp;omega) j
      rw [List.length_append,show d+1+1+j = d+1+j+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (bundle (fun _ hh => hs.carry _ (List.mem_cons_of_mem _ hh)) (fun _ hh => hs.small _ (List.mem_cons_of_mem _ hh)) (isOT_app_right hs.ot))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2


theorem expand_rises (A : Mat) (d n : Nat) (hs : Bundle g s S) :
    expand (A ++ unitRow d (s+1) S ++ [(d+1,s+2,1)]) n = A ++ rises d (s+1) S n := by
  let r := s+1
  let B := unitRow d r S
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
  have hw : N = (A++[(d,r,0)]) ++ row (d+1) r S ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unitRow]
  have ha : Above N A.length (A++[(d,r,0)]).length (d+1) := by
    simp [Above];intro l h h';omega
  have hf : Floor (d+1) (row (d+1) r S) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r S (i := i))
  have hx := above_append hw ha (fun hi => hf hi)
  rw [show (A++[(d,r,0)] ++ row (d+1) r S) = M by simp [M,B,unitRow]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unitRow (d+j) (s+1+j) S := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]
    have h2 := copy_row hw hs hd ha j
    rw [List.length_append,show d+1+j = d+j+1 by omega] at h2
    have hg : Copies N A.length A.length j B (unitRow (d+j) (s+1+j) S) := h1.join h2
    apply List.ext_getElem (by simp [hg.1])
    intro k hk hk'
    have hh := hg.2 k (by simpa using hk)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unitRow (d+j) (s+1+j) S)[k] = printCol N A.length (A.length+k) j from hh,printCol]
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
end Ytosk.Inverse.Deep
