import Inverse.VaultOpenBand

/-! # Consecutive 111 columns with independently labelled bands -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
abbrev Segment := List (Mat × T)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

def tile (L : Segment) := Index.tailBlock 0 L
def tape (X : List Segment) := X.flatMap tile
def line (X : List Segment) := [(0,0,0)] ++ tape X
def Valid (X : List Segment) := ∀ L ∈ X, Placed 0 L

theorem tile_eq (L : Segment) : tile L = (1,1,1)::pieces L := rfl
theorem cons (L : Segment) (X : List Segment) : tape (L::X) = tile L ++ tape X := rfl
theorem first (X : List Segment) (h : tape X ≠ []) : entry (tape X) 0 0 = 1 := by
  cases X with
  | nil => contradiction
  | cons => rfl

theorem view (he : N = P ++ tile L ++ tape X) (hd : Placed 0 L) (hc : Cons N ρ) :
    BandView N (P.length+1) 2 1 L ρ := by
  let A := P ++ [(1,1,1)]
  have ha : A.length = P.length+1 := by simp [A]
  have hh : N = A ++ Groups.band 2 1 L ++ tape X := by rw [he];simp [A,tile_eq,original]
  rw [← ha]
  refine OpenBand.band_view ?_ ?_ ?_ hd.1 hc
  · rw [hh,← band_length 2 1,← List.length_append,List.take_left]
  · simp [hh,band_length]
  intro h
  rw [hh,← band_length 2 1,← List.length_append]
  rw [show entry (A ++ Groups.band 2 1 L ++ tape X) 0 (A ++ Groups.band 2 1 L).length =
    entry (tape X) 0 0 from Blocks.ent_right _ _ 0 0]
  rw [first X (by simp [hh,band_length] at h;exact List.length_pos_iff.mp h)]
  decide

def PlainAt (M : Mat) (i : Nat) :=
  1 ≤ entry M 0 i ∧ (par M 1 i = some 0 → entry M 2 i = 1)

theorem plain (he : N = P ++ tape X) (hd : Valid X) (hc : Cons N ρ)
    (hi : P.length ≤ i) (hl : i < N.length) : PlainAt N i := by
  induction X generalizing P with
  | nil => rw [he,show tape [] = [] from rfl,List.append_nil] at hl;omega
  | cons L X ih =>
    rw [cons,← List.append_assoc] at he
    have hv := view he (hd L (by simp)) hc
    by_cases hh : (P++tile L).length ≤ i
    · exact ih he (fun m hm => hd m (by simp [hm])) hh
    rcases hi.eq_or_lt with rfl|hi
    · have ht : col N P.length = (1,1,1) := by
        rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ tape X) 0
      exact ⟨(e0_of_col ht).symm.le,fun _ => e2_of_col ht⟩
    have ht : i < P.length+1+(pieces L).length := by
      rw [List.length_append,tile_eq,List.length_cons] at hh;omega
    have hu := hv.past i hi ht
    refine ⟨by omega,fun hp => ?_⟩
    rcases hu.eq_or_lt with h|h
    · exact e2_of_col (hv.cols _ ((hv.hits i).mpr ⟨hi,ht,h.symm⟩))
    exact (hv.unlinked i hi ht h ⟨by omega,hl,.single ((par1_iff _ hl).mp hp)⟩).elim

structure Clear (N : Mat) : Prop where
  root : col N 0 = (0,0,0)
  inside : ∀ i, 0 < i → i < N.length → PlainAt N i

theorem clean (hd : Valid X) (hc : Cons (line X) ρ) : Clear (line X) :=
  ⟨rfl,fun _ hi hl => plain (P:=[(0,0,0)]) rfl hd hc hi hl⟩

theorem Clear.atomic (h : Clear N) (hn : N ≠ []) : Atomic N :=
  ⟨hn,fun i hi hl => (h.inside i hi hl).1⟩

theorem Clear.parent (h : Clear N) (hi : 0 < i) (hl : i < N.length)
    (hv : col N i = (1,1,1)) : par N 0 i = some 0 ∧ par N 1 i = some 0 := by
  have hp : par N 0 i = some 0 := by
    rw [par0_spec,e0_of_col hv,e0_of_col h.root]
    exact ⟨hi,by decide,fun j hj hj' => (h.inside j hj (hj'.trans hl)).1⟩
  refine ⟨hp,?_⟩
  rw [par,hp,climb,if_pos (by rw [e1_of_col h.root,e1_of_col hv];decide)]

theorem Clear.no_upgrade (h : Clear N) (hp : par N 1 i = some 0) :
    isUpg N i ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨j,hj,hu⟩
  have he : upg N j = some i := by simpa using hu
  obtain ⟨m,hm,hq,_⟩ := upg_spec he
  rw [hp] at hq
  cases hq
  exact (upg_e12 he).2 ((h.inside j (par_lt _ _ _ _ hm) (List.mem_range.mp hj)).2 hm)

#print axioms clean
#print axioms Clear.no_upgrade
end Tags
end Ytosk.Inverse.Vault
