import Ytosk.V3SibSeq
import Inverse.LinkLower

/-! # A marker followed by a row with a lowered final subscript -/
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
variable {t u q l : Nat} {ρ : Valn}

structure Row (M : Mat) (p r j n : Nat) (L : List (Mat × T)) (ρ : Valn) : Prop where
  root : col M p = (j*2,j,0)
  kids : children M p = [p+1]
  mark : Tag M p (p+1) j L ρ [r]
  len : r+n < M.length
  atCol : ∀ i < n, col M (r+i) = (j*2+2+i,j+1,0)
  tip : col M (r+n) = (j*2+2+n,j,0)
  below : r+n+1 < M.length → entry M 0 (r+n+1) ≤ j*2

theorem stop_col (hi : i < n) : col (stop d j n) i = (d+i,j+1,0) := by
  rw [stop,← col_take _ (show i < (rail d (j+1) n).length by simpa),List.take_left]
  exact rail_col hi

theorem end_col (d j n : Nat) : col (stop d j n) n = (d+n,j,0) := by
  simpa using Blocks.col_right (rail d (j+1) n) [(d+n,j,0)] 0

theorem stop_zero (d j n : Nat) : entry (stop d j n) 0 0 = d := by
  cases n with
  | zero => exact e0_of_col (end_col _ _ _)
  | succ => exact e0_of_col (stop_col (Nat.succ_pos _))

theorem make_row (he : M = P ++ block j L ++ stop (j*2+2) j n ++ Q) (hd : Sound L)
    (hc : Cons M ρ) (hs : Q ≠ [] → entry Q 0 0 ≤ j*2) :
    Row M P.length (P ++ block j L).length j n L ρ := by
  let p := P.length
  let r := (P ++ block j L).length
  have hl : r = p+1+1+(pieces L).length := by
    simp [r,p,block_len,Layers.size,span];omega
  have hh : r+n+1 = (P ++ block j L ++ stop (j*2+2) j n).length := by
    simp only [stop,r,List.length_append,List.length_singleton,rail_len];omega
  have hm : M.length = r+n+1+Q.length := by rw [he,List.length_append,hh]
  have ht (h : r+n+1 < M.length) : entry M 0 (r+n+1) ≤ j*2 := by
    rw [he,hh]
    exact (Blocks.ent_right _ _ 0 0).trans_le (hs (List.length_pos_iff.mp (by omega)))
  have hp : col M p = (j*2,j,0) := by
    simp only [he,List.append_assoc,part_eq];exact Blocks.col_right P _ 0
  have hq : col M (p+1) = (j*2+1,j+1,1) := by
    rw [he,List.append_assoc,List.append_assoc,part_eq,Blocks.col_right];rfl
  have hv : BandView M (p+1+1) (j*2+2) (j+1) L ρ := by
    let A := P ++ [(j*2,j,0)]
    rw [show p+1 = A.length by simp [A,p]]
    refine band_after (Q := stop (j*2+2) j n ++ Q) ?_ hd hc ?_
    · simp [A,he,part_eq,tailBlock]
    intro
    rw [← entry_take _ _ (show 0 < (stop (j*2+2) j n).length by simp [stop]),List.take_left,stop_zero]
  have hc' (i : Nat) (hi : i ≤ n) : col M (r+i) = col (stop (j*2+2) j n) i := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ (show i < (stop (j*2+2) j n).length by
      simp [stop];omega),List.take_left]
  have hf (i : Nat) (hi : i < n) := (hc' i hi.le).trans (stop_col hi)
  have he' := (hc' n le_rfl).trans (end_col _ _ _)
  have hr : entry M 0 r = j*2+2 ∧ entry M 2 r = 0 := by
    cases n with
    | zero => exact ⟨e0_of_col he',e2_of_col he'⟩
    | succ => exact ⟨e0_of_col (hf 0 (by omega)),e2_of_col (hf 0 (by omega))⟩
  have hg (i : Nat) (hi : r < i) (hi' : i < r+n+1) : j*2+2 < entry M 0 i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rcases (show i ≤ n by omega).eq_or_lt with rfl|h
    · rw [e0_of_col he'];omega
    rw [e0_of_col (hf _ h)];omega
  have hx (i : Nat) (hi : p+1 < i) (hi' : i < r+n+1) : j*2+2 ≤ entry M 0 i := by
    rcases lt_trichotomy i r with hh|rfl|hh
    · exact hv.past _ hi (by omega)
    · exact hr.1.symm.le
    exact (hg _ hh hi').le
  have hk : children M p = [p+1] := by
    apply eq_of_sorted_mem _ _ (children_sorted _ _) (by simp)
    intro i
    rw [children_between (by rw [e0_of_col hp]) (by omega) (show r+n+1 ≤ M.length by omega)
      (fun h => (ht h).trans_lt (Nat.lt_succ_self _)) (fun _ => e0_of_col hq) ?_,List.mem_singleton]
    · refine ⟨fun ⟨hi,hi',he⟩ => ?_,?_⟩
      · by_contra h;have := hx i (by omega) hi';omega
      rintro rfl;exact ⟨by omega,by omega,e0_of_col hq⟩
    intro i hi hi'
    rcases (show p+1 ≤ i by omega).eq_or_lt with rfl|h
    · exact (e0_of_col hq).symm.le
    exact Nat.le_of_succ_le (hx _ h hi')
  have h1 := tag_kids hv hq hl (show r ≤ r+n+1 by omega) (by omega)
    (fun h => by have := ht h;omega) (fun _ => hr.1) hg
  rw [if_pos (by omega)] at h1
  have h2 : par M 1 (p+1) = some p := by
    rw [par,(mem_children_iff.mp (show p+1 ∈ children M p by simp [hk])).2,
      climb,if_pos (by simp [e1_of_col hp,e1_of_col hq])]
  exact ⟨hp,hk,⟨by omega,hq,h2,hv,h1,.inr ⟨_,rfl,hr.2⟩⟩,by omega,hf,he',ht⟩


namespace Row
variable (h : Row M p r j n L ρ)
include h

theorem base : par M 0 r = some (p+1) :=
  (mem_children_iff.mp (by rw [h.mark.kids];simp : r ∈ children M (p+1))).2

theorem tag : par M 0 (p+1) = some p :=
  (mem_children_iff.mp (show p+1 ∈ children M p by rw [h.kids];simp)).2

theorem depth (hi : i ≤ n) : entry M 0 (r+i) = j*2+2+i := by
  rcases hi.eq_or_lt with rfl|hi
  · exact e0_of_col h.tip
  exact e0_of_col (h.atCol _ hi)

theorem plain (hi : i ≤ n) : entry M 2 (r+i) = 0 := by
  rcases hi.eq_or_lt with rfl|hi
  · exact e2_of_col h.tip
  exact e2_of_col (h.atCol _ hi)

theorem north (hi : i < n) : par M 0 (r+i+1) = some (r+i) := by
  rw [par0_spec,h.depth hi.le,Nat.add_assoc r,h.depth hi]
  exact ⟨by omega,by omega,by intros;omega⟩

theorem skip {test : Nat → Bool} (ht : ∀ t < i, test (r+t) = false) (hi : i ≤ n) :
    climb (par M 0) test (r+i+1) (par M 0 (r+i)) =
      climb (par M 0) test (r+1) (par M 0 r) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc,h.north hi,climb,ht _ (by omega),if_neg (by decide : ¬false = true)]
    exact ih (fun _ hx => ht _ (by omega)) (by omega)

theorem parent_eq (hi : i ≤ n) :
    par M 1 (r+i) = if i = n then par M 1 p else some p := by
  have hv : entry M 1 (r+i) = if i = n then j else j+1 := by
    rcases hi.eq_or_lt with rfl|hh
    · rw [if_pos rfl,e1_of_col h.tip]
    rw [if_neg hh.ne,e1_of_col (h.atCol _ hh)]
  have hh := par_lt _ _ _ _ h.base
  rw [par,hv,h.skip _ hi,h.base,climb,e1_of_col h.mark.atCol,if_neg (by split <;> simp),h.tag]
  · cases he : r with
    | zero => omega
    | succ r =>
      rw [climb,e1_of_col h.root]
      by_cases hi : i = n
      · simp only [if_pos hi,decide_eq_true_eq,Nat.lt_irrefl,if_false]
        conv_rhs => rw [par,e1_of_col h.root]
        cases hp : par M 0 p with
        | none => cases r <;> rfl
        | some q =>
          have := par_lt _ _ _ _ hp
          exact climb_fuel (par_lt _ _) _ _ _ _ (by omega) (by omega)
      simp [hi]
  intro t ht
  rw [e1_of_col (h.atCol _ (ht.trans_le hi))]
  split <;> simp

theorem upgrade (hi : i < n) : upg M (r+i) = some (p+1) := by
  have he := h.depth (show i+1 ≤ n from hi)
  have hz := h.plain (show i+1 ≤ n from hi)
  rw [← Nat.add_assoc] at he hz
  rw [upg,e1_of_col (h.atCol i hi),e2_of_col (h.atCol i hi),if_neg (by have := h.len;omega),
    h.parent_eq hi.le,if_neg hi.ne]
  simp only [e0_of_col h.root,e2_of_col h.root]
  rw [if_neg (fun hv => by rw [e2_of_col hv.2] at hz;contradiction),h.skip _ hi.le,h.base,climb]
  · simp [h.mark.parent,h.mark.atCol,e0_of_col h.mark.atCol,he];omega
  intro t ht
  simp [h.atCol _ (ht.trans hi)]

theorem limits (hi : i ≤ n) (ht : q < M.length) (hh : par M 0 q = some (r+i)) :
    q = r+i+1 ∧ i < n := by
  obtain ⟨hl,he,hg⟩ := (par0_spec M).mp hh
  rw [h.depth hi] at he
  have hq : q ≤ r+n := by
    by_contra hq
    have hs := h.below (by omega)
    rcases (show r+n+1 ≤ q by omega).eq_or_lt with rfl|hu
    · omega
    have := hg _ (by omega) hu;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ q by omega)
  have hl' : k = i+1 := by
    by_contra hn
    have ht := hg (r+(i+1)) (by omega) (by omega)
    rw [h.depth (show k ≤ n by omega),h.depth (show i+1 ≤ n by omega)] at ht;omega
  exact ⟨by omega,by omega⟩

theorem leaf : children M (r+n) = [] := by
  apply children_eq_of (by simp)
  intro i
  simp only [List.not_mem_nil,iff_false]
  rintro ⟨hi,hp⟩
  exact lt_irrefl _ (h.limits le_rfl hi hp).2

theorem branch (hi : i < n) : children M (r+i) = [r+i+1] := by
  apply children_eq_of (by simp)
  intro q
  rw [List.mem_singleton]
  refine ⟨fun ⟨hl,hp⟩ => (h.limits hi.le hl hp).1,?_⟩
  rintro rfl;exact ⟨by have := h.len;omega,h.north hi⟩

theorem value (hc : Cons M ρ) (hv : ∀ i < n, ρ.v (r+i) = s)
    (he : ρ.o (r+n) = y) (ho : isOT (tower s y n) = true) :
    ρ.o r = tower s y n := by
  suffices ∀ k i, i+k = n → isOT (tower s y k) = true → ρ.o (r+i) = tower s y k from
    this n 0 (by omega) ho
  intro k
  induction k with
  | zero => intro i hi _;rw [show i = n by omega];exact he
  | succ k ih =>
    intro i hi ht
    have hi' : i < n := by omega
    have hf := (isOT_psi_iff.mp ht).2.1
    have hh : ρ.o (r+i+1) = tower s y k := ih (i+1) (by omega) hf
    have he' : entry M 2 (r+i+1) = 0 := by rw [Nat.add_assoc r];exact h.plain hi'
    rw [(hc _ (by have := h.len;omega : r+i < M.length)).1,oRhs,hv _ hi',h.branch hi',
      List.map_singleton,cnt,if_neg (fun h => by have := e2_of_col h;rw [he'] at this;contradiction),
      if_neg (fun h => noUpgrade he' h.1),hh,sumN_single hf]
    exact sf_ot ht


theorem read (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true)
    (hd : Placed 0 L) (es : add a (unit L) = s) (g : Gap s (tower s (Om x) n))
    (hf : ρ.v (r+n) = x) :
    ρ.o p = psi a (psi s (tower s (Om x) n) z) z := by
  have hm := (h.mark.subscript hc hv ha hd).trans es
  have hu (i : Nat) (hi : i < n) : ρ.v (r+i) = s := by
    rw [(hc _ (by have := h.len;omega : r+i < M.length)).2,vRhs,
      e1_of_col (h.atCol i hi),e2_of_col (h.atCol i hi),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,h.parent_eq hi.le,if_neg hi.ne,vOpt,hv,h.upgrade hi]
    have ht : last s = unit L := by
      obtain ⟨u,v,e⟩ := (single hd).2
      rw [← es,e,last_add]
    simp only [hm,ht]
    rw [sf_ot (isOT_add ha (single hd).1),es]
  have hj := (isOT_psi_iff.mp g.ot).2.1
  have hb := (isOT_psi_iff.mp hj).2.1
  have he : ρ.o (r+n) = Om x := by
    rw [(hc _ h.len).1,oRhs,hf,h.leaf,List.map_nil,sumN_nil]
    apply sf_ot
    clear g hj hu hf h
    induction n with
    | zero => exact hb
    | succ n ih => exact ih (isOT_arg hb)
  have hh := h.value hc hu he hb
  have hz := h.plain (Nat.zero_le _)
  rw [Nat.add_zero] at hz
  have ht : topped M (p+1) = false := by
    have hn : col M r ≠ bump M (p+1) := fun he => by rw [e2_of_col he] at hz;contradiction
    rw [topped,h.mark.kids]
    simp [hn]
  rw [(hc _ (Nat.lt_trans (Nat.lt_succ_self _) h.mark.lt)).1,oRhs,hv,h.kids,List.map_singleton,
    cnt,if_neg (by rw [h.mark.atCol,bump,e1_of_col h.root];simp),if_neg (by simp [ht]),
    (hc _ h.mark.lt).1,oRhs,hm,h.mark.kids,List.map_append,zero_prefix h.mark.zeros,
    List.map_singleton,Lift.clean hz,hh,sumN_single hb,sf_ot hj,sumN_single hj]
  exact sf_ot (g.valid ha)

end Row
#print axioms Row.read
#print axioms Row.parent_eq
end LinkFirst
end Ytosk.Inverse.Index

