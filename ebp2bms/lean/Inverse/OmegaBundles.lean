import Inverse.GroveIndex
import Inverse.LinkEnter

/-! # Repeated last siblings in the omega-index tower -/
namespace Ytosk.Inverse.Index.OmegaTower.Bundle
open T Forest Levels
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
open Mountain (upper upper_ge)
open Term (exbOT)

variable {n k i j r p q t m l : Nat} {M : Mat} {ρ : Valn} {x y : T}

def row (n k : Nat) := base n ++ List.replicate k (n+2,1,0)
def mark (i r : Nat) := if i = 0 then (1,1,1) else (i+1,r,0)
def mat (n k i r : Nat) := row n k ++ [mark i r]
def endAt (n k : Nat) := n+2+k

@[simp] theorem length (n k : Nat) : (row n k).length = endAt n k := by simp [row,endAt]
@[simp] theorem size (n k i r : Nat) : (mat n k i r).length = endAt n k+1 := by simp [mat]

theorem row_succ (n k : Nat) : row n (k+1) = mat n k (n+1) 1 := by
  simp [row,mat,mark,List.replicate_succ',List.append_assoc]

theorem last (n k i r : Nat) : col (mat n k i r) (endAt n k) = mark i r := by
  rw [← length];exact Blocks.col_right _ _ 0

theorem start (hj : j ≤ n) :
    col (mat n k i r) (j+1) = (j+1,1,if j = 0 then 1 else 0) := by
  have hh : j+1 < (base n).length := by simp;omega
  rw [mat,row,List.append_assoc,← col_take _ hh,List.take_left]
  have ht := spine hj 0 0
  rw [cap,← col_take _ hh,List.take_left] at ht
  exact ht

theorem leaf (hj : j < k) : col (mat n k i r) (n+2+j) = (n+2,1,0) := by
  rw [mat,← col_take _ (by simp [endAt];omega : n+2+j < (row n k).length),List.take_left,row,
    ← len n,Blocks.col_right,len]
  simp [col,hj]

theorem dep (hj : j ≤ n+1) : entry (mat n k i r) 0 j = j := by
  cases j with
  | zero => rfl
  | succ j => exact e0_of_col (start (Nat.le_of_succ_le_succ hj))

theorem middle (hl : n+2 ≤ j) (hj : j < endAt n k) : col (mat n k i r) j = (n+2,1,0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact leaf (Nat.lt_of_add_lt_add_left hj)

theorem labels (hp : 0 < j) (hj : j < endAt n k) :
    entry (mat n k i r) 1 j = 1 ∧ entry (mat n k i r) 2 j = (if j = 1 then 1 else 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  by_cases h : j ≤ n
  · rw [e1_of_col (start h),e2_of_col (start h)];simp
  have hh := middle (by omega) hj (i:=i) (r:=r)
  rw [e1_of_col hh,e2_of_col hh,if_neg (by omega)];simp

theorem parent (hp : 0 < j) (hj : j < endAt n k) :
    par (mat n k i r) 0 j = some (min (j-1) (n+1)) := by
  rw [par0_spec,dep (min_le_right _ _)]
  by_cases h : j ≤ n+1
  · rw [dep h,min_eq_left (by omega)];exact ⟨by omega,by omega,by intros;omega⟩
  rw [e0_of_col (middle (by omega) hj),min_eq_right (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro t ht ht'
  rw [e0_of_col (middle (by omega) (ht'.trans hj))]

theorem last_par (hi : i ≤ n+1) : par (mat n k i r) 0 (endAt n k) = some i := by
  have hh : entry (mat n k i r) 0 (endAt n k) = i+1 := by
    rw [e0_of_col (last _ _ _ _)]
    cases i <;> rfl
  rw [par0_spec,hh,dep hi]
  refine ⟨by unfold endAt;omega,by omega,?_⟩
  intro j hj hj'
  by_cases h : j ≤ n+1
  · rw [dep h];omega
  rw [e0_of_col (middle (by omega) hj')];omega

theorem par_one (hs : Principal.standard (mat n k i r)) (hj : j ≤ endAt n k)
    (he : entry (mat n k i r) 1 j = 1) :
    par (mat n k i r) 1 j = some 0 := by
  have hv := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨p,hp⟩ := par1_exists hv.e00 hv.r01 (by rw [he];omega : 0 < entry (mat n k i r) 1 j)
  have ht := par1_entry_lt hp
  have hl := par_lt _ _ _ _ hp
  by_cases h : p = 0
  · rwa [h] at hp
  rw [(labels (Nat.pos_of_ne_zero h) (hl.trans_le hj)).1,he] at ht
  exact (lt_irrefl _ ht).elim


def siblings (n k : Nat) := List.range' (n+2) k

theorem mem {u : Nat} : u ∈ siblings n k ↔ n+2 ≤ u ∧ u < endAt n k  := by
  simp only [siblings,List.mem_range',one_mul,endAt]
  constructor
  · rintro ⟨i,hi,rfl⟩;omega
  exact fun h => ⟨u-(n+2),by omega,by omega⟩

theorem kids (hi : i ≤ n+1) (hj : j ≤ n+1) :
    children (mat n k i r) j =
      (if j = n+1 then siblings n k else [j+1]) ++ (if j = i then [endAt n k] else []) := by
  apply eq_of_sorted_mem _ _ (children_sorted _ _)
  · rw [List.pairwise_append]
    refine ⟨?_,by split <;> simp,?_⟩
    · split
      · exact List.pairwise_lt_range' _ (by decide)
      simp
    intro u hu v hv
    split at hv <;> simp at hv
    subst v
    split at hu
    · exact (mem.mp hu).2
    simp at hu;unfold endAt;omega
  intro u
  rw [mem_children_iff,size,List.mem_append]
  rcases lt_trichotomy u (endAt n k) with h|rfl|h
  · by_cases hh : u = 0
    · subst u;split <;> split <;> simp [mem,endAt,par,Ytosk.prev,climb] <;> omega
    rw [parent (Nat.pos_of_ne_zero hh) h]
    split <;> split <;> simp [mem] <;> omega
  · rw [last_par hi]
    split <;> split <;> simp [mem,endAt] <;> omega
  split <;> split <;> simp [mem] <;> unfold endAt at * <;> omega

theorem empty_children (hi : i ≤ n+1) (hj : n+2 ≤ j) :
    children (mat n k i r) j = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hu
  rw [size] at hl
  have he := par_lt _ _ _ _ hp
  rcases (show u ≤ endAt n k by omega).eq_or_lt with rfl|h
  · rw [last_par hi] at hp;simp at hp;omega
  rw [parent (by omega) h] at hp;simp at hp;omega


theorem index (hs : Principal.standard (mat n k i r)) (hp : 0 < j) (hj : j < endAt n k) :
    par (mat n k i r) 1 j = some 0 := par_one hs hj.le (labels hp hj).1

theorem path (hs : Principal.standard (mat n k i r)) (hp : 1 < j) (hj : j < endAt n k)
    (hx : j+1 = endAt n k ∧ i = 0) : upg (mat n k i r) j = some (endAt n k) := by
  have ht : col (mat n k i r) (j+1) = (1,1,1) := by rw [hx.1,last,hx.2];rfl
  have hq : par (mat n k i r) 1 (j+1) = some 0 := par_one hs hx.1.le (e1_of_col ht)
  obtain ⟨h1,h2⟩ := labels (i:=i) (r:=r) (by omega : 0 < j) hj
  rw [upg,h1,h2,if_neg hp.ne',size,if_neg (by omega),index hs (by omega) hj]
  change (if _ ∧ col _ _ = (1,1,1) then _ else _) = _
  rw [if_pos ⟨hq,ht⟩,hx.1]

theorem prior (hs : Principal.standard (mat n k i r)) (hp : 1 < j) (hj : j < endAt n k)
    (hx : ¬ (j+1 = endAt n k ∧ i = 0)) : upg (mat n k i r) j = some 1 := by
  let C := mat n k i r
  have ht : 1 < entry C 0 (j+1) ∧ entry C 2 (j+1) = 0 := by
    unfold C
    rcases (show j+1 ≤ endAt n k by omega).eq_or_lt with he|he
    · rw [he]
      cases i with
      | zero => exact (hx ⟨he,rfl⟩).elim
      | succ i => rw [e0_of_col (last _ _ _ _),e2_of_col (last _ _ _ _)];exact ⟨show 1 < i+1+1 by omega,rfl⟩
    refine ⟨?_,(labels (by omega) he).2.trans (if_neg (by omega))⟩
    by_cases hl : j+1 ≤ n+1
    · rw [dep hl];omega
    rw [e0_of_col (middle (by omega) he)];omega
  obtain ⟨h1,h2⟩ := labels (i:=i) (r:=r) (by omega : 0 < j) hj
  rw [upg,h1,h2,if_neg hp.ne',size,if_neg (by omega),index hs (by omega) hj]
  change (if _ ∧ col C _ = (1,1,1) then _ else _) = _
  rw [if_neg (fun h => by have := e2_of_col h.2;have := ht.2;omega)]
  have H (a b : Nat) (ha : 0 < a) (hl : a ≤ n+1) (hb : a < b) :
      climb (par C 0) (fun q => decide (par C 1 q = some 0 ∧ col C q = (1,1,1) ∧
        entry C 0 q < entry C 0 (j+1))) b (some a) = some 1 := by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      by_cases h : a = 0
      · subst a;rw [climb,if_pos (by rw [decide_eq_true_eq];exact ⟨rfl,rfl,ht.1⟩)]
      have hh : col C (a+1) = (a+1,1,0) := by simpa [h] using start (i:=i) (r:=r) (k:=k) (by omega : a ≤ n)
      have he : par C 0 (a+1) = some a := by
        unfold C;rw [parent (by omega) (by unfold endAt;omega),Nat.add_sub_cancel,min_eq_left (by omega)]
      rw [climb,if_neg (by simp [hh]),he];exact ih _ (by omega) (by omega) (by omega)
  rw [parent (by omega) hj]
  exact H _ _ (by omega) (by omega) (by omega)

theorem root_v (hc : Cons (mat n k i r) ρ) : ρ.v 0 = z := by
  rw [(hc _ (by simp [endAt] : 0 < (mat n k i r).length)).2,vRhs,
    if_pos (show entry (mat n k i r) 1 0 = 0 from rfl)]

theorem first_v (hc : Cons (mat n k i r) ρ) : ρ.v 1 = wT := by
  have he : ∀ u ∈ children (mat n k i r) 1, bumpTerm (mat n k i r) ρ 1 u = z := by
    intro u hu
    obtain ⟨hl,hp⟩ := mem_children_iff.mp hu
    have ht := par_lt _ _ _ _ hp
    rw [size] at hl
    rw [bumpTerm,if_neg];intro hh
    rcases (show u ≤ endAt n k by omega).eq_or_lt with rfl|hh'
    · rw [last,show bump (mat n k i r) 1 = (2,1,1) from rfl] at hh;cases i <;> simp [mark] at hh
    have := e2_of_col hh
    rw [(labels (by omega) hh').2,if_neg (by omega)] at this;contradiction
  rw [(hc _ (by simp [endAt] : 1 < (mat n k i r).length)).2,vRhs,
    show entry (mat n k i r) 1 1 = 1 from rfl, show entry (mat n k i r) 2 1 = 1 from rfl,
    if_neg (by decide),if_neg (by decide),show par (mat n k i r) 1 1 = some 0 from rfl,vOpt,root_v hc]
  generalize children _ 1 = l at *
  have hz : sumN (([one] ++ (l.map (bumpTerm (mat n k i r) ρ 1)))) = one := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append,List.map_singleton,← List.append_assoc,sumN_snoc,he _ (by simp),
        ih (fun _ h => he _ (by simp [h]))]
      rfl
  rw [← List.singleton_append,hz];rfl


theorem marker_v (hs : Principal.standard (mat n k 0 r)) (hc : Cons (mat n k 0 r) ρ) :
    ρ.v (endAt n k) = wT := by
  have he : col (mat n k 0 r) (endAt n k) = (1,1,1) := last _ _ _ _
  rw [(hc _ (by simp : endAt n k < (mat n k 0 r).length)).2,vRhs,e1_of_col he,e2_of_col he,
    if_neg (by decide),if_neg (by decide),par_one hs le_rfl (e1_of_col he),vOpt,root_v hc,
    empty_children (by omega) (by unfold endAt;omega)]
  rfl

theorem label_v (hs : Principal.standard (mat n k i r)) (hc : Cons (mat n k i r) ρ)
    (hp : 0 < j) (hj : j < endAt n k) : ρ.v j = wT := by
  rcases (show 1 ≤ j from hp).eq_or_lt with h|h
  · subst j;exact first_v hc
  obtain ⟨h1,h2⟩ := labels (i:=i) (r:=r) hp hj
  rw [(hc _ (by simp;omega : j < (mat n k i r).length)).2,vRhs,h1,h2,if_neg h.ne',
    if_neg (by decide),if_pos rfl,index hs hp hj,vOpt,root_v hc]
  by_cases hx : j+1 = endAt n k ∧ i = 0
  · rw [path hs h hj hx]
    obtain ⟨_,rfl⟩ := hx
    simp only [marker_v hs hc];rfl
  rw [prior hs h hj hx]
  simp only [first_v hc];rfl

#print axioms label_v
end Ytosk.Inverse.Index.OmegaTower.Bundle

