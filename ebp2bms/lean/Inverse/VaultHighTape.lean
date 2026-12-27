import Inverse.VaultHighDiag

/-! # A list of arbitrary groups after the initial tower -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

namespace Horizontal
open Vault.Tags (PlainAt first cons lengths tile_eq)
variable {X : List Segment}

def Valid (k : Nat) (X : List Segment) := ∀ L ∈ X, Placed k L

theorem view (he : N = P ++ tile L ++ tape X) (hd : Placed k L) (hc : Cons N ρ) :
    BandView N (P.length+1) 2 1 L ρ := by
  let A := P ++ [(1,1,1)]
  have ha : A.length = P.length+1 := by simp [A]
  have hh : N = A ++ Groups.band 2 1 L ++ tape X := by rw [he];simp [A,tile_eq,Groups.original]
  rw [← ha]
  refine Vault.OpenBand.band_view ?_ ?_ ?_ hd.1 hc
  · rw [hh,← band_length 2 1,← List.length_append,List.take_left]
  · simp [hh,band_length]
  intro h
  rw [hh,← band_length 2 1,← List.length_append]
  rw [show entry (A ++ Groups.band 2 1 L ++ tape X) 0 (A ++ Groups.band 2 1 L).length =
    entry (tape X) 0 0 from Blocks.ent_right _ _ 0 0]
  rw [Vault.Tags.first X (by simp [hh,band_length] at h;exact List.length_pos_iff.mp h)]
  decide


theorem plain (he : N = P ++ tape X) (hd : Valid k X) (hc : Cons N ρ)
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


structure Clear (k : Nat) (N : Mat) : Prop where
  init : Initial N k
  inside : ∀ i, pos k ≤ i → i < N.length → PlainAt N i

theorem clean (he : N = Groups.chain k L ++ tape X) (d : Placed k L)
    (hd : Valid k X) (hc : Cons N ρ) : Clear k N := by
  have hh : N = base k ++ tape (L::X) := by rw [he,split,List.append_assoc,cons]
  have hv : Valid k (L::X) := by
    intro K hk;rcases List.mem_cons.mp hk with rfl|hk
    · exact d
    exact hd K hk
  have hi (i : Nat) (h : pos k ≤ i) (hl : i < N.length) : PlainAt N i :=
    plain hh hv hc (by rw [size_base];exact h) hl
  refine ⟨start_at ?_ he,hi⟩
  refine ⟨List.length_pos_iff.mp (by rw [hh,List.length_append,size_base];unfold span;omega),?_⟩
  intro i hp hl
  rcases Nat.lt_or_ge i (pos k) with ht|ht
  · have ht' : i < (base k).length := by rw [size_base];exact ht
    rw [hh,← entry_take _ _ ht',List.take_left]; exact Mlen_e0_pos ht hp
  exact (hi i ht hl).1

namespace Clear
variable (h : Clear k N)
include h
theorem parent (hi : 0 < i) (hl : i < N.length)
    (hv : col N i = (1,1,1)) : par N 0 i = some 0 ∧ par N 1 i = some 0 := by
  have hp : par N 0 i = some 0 := by
    rw [par0_spec,e0_of_col hv,e0_of_col h.init.head]
    exact ⟨hi,by decide,fun j hj hj' => h.init.atom.2 j hj (hj'.trans hl)⟩
  refine ⟨hp,?_⟩
  rw [par,hp,climb,if_pos (by rw [e1_of_col h.init.head,e1_of_col hv];decide)]

theorem no_upgrade (hi : pos k < i) (hp : par N 1 i = some 0) :
    isUpg N i ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨j,hj,hu⟩
  have he : upg N j = some i := by simpa using hu
  obtain ⟨m,hm,hq,_,hh⟩ := upg_spec he
  rw [hp] at hq
  cases hq
  have hl : pos k ≤ j := by rcases hh with rfl|⟨_,hh⟩ <;> omega
  exact (upg_e12 he).2 ((h.inside j hl (List.mem_range.mp hj)).2 hm)
end Clear

theorem tag (he : N = P ++ tile L ++ tape X) (hd : Placed k L) (hc : Cons N ρ)
    (ha : Clear k N) (hp : 0 < P.length) :
    Index.Tag N 0 P.length 0 L ρ [] := by
  obtain ⟨h₁,h₂,h₃⟩ := lengths he
  have hl := h₁.trans_le h₂
  have hq : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ tape X) 0
  have hpar := (ha.parent hp hl hq).2
  have hv := view he hd hc
  have hs : (P++tile L).length < N.length → entry N 0 (P++tile L).length < 2 := by
    intro h
    rw [he]
    have ht : entry (P ++ tile L ++ tape X) 0 (P ++ tile L).length = entry (tape X) 0 0 :=
      Blocks.ent_right _ _ 0 0
    rw [ht,Vault.Tags.first X (by simp [he] at h;exact List.length_pos_iff.mp h)]
    decide
  refine ⟨hl,hq,hpar,hv,?_,.inl rfl⟩
  exact Index.tag_kids (j:=0) hv hq h₃ le_rfl h₂ hs
    (fun h => (lt_irrefl _ h).elim) (by intros;omega) |>.trans (by simp)

theorem roots (he : N = P ++ tile L ++ tape X) (hd : Placed k L) (hc : Cons N ρ)
    (ha : Clear k N) (hp : 0 < P.length) :
    list N 0 P.length N.length = P.length :: list N 0 (P++tile L).length N.length := by
  obtain ⟨h₁,h₂,h₃⟩ := lengths he
  have hl := h₁.trans_le h₂
  have hq : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ tape X) 0
  have hpar := (ha.parent hp hl hq).1
  apply eq_of_sorted_mem _ _ (sorted ..)
  · rw [List.pairwise_cons]
    exact ⟨fun i hi => h₁.trans_le (mem.mp hi).2.1,sorted ..⟩
  intro i
  rw [mem,List.mem_cons,mem]
  constructor
  · rintro ⟨⟨hi,ht⟩,hx,_⟩
    rcases hx.eq_or_lt with rfl|hx
    · exact .inl rfl
    refine .inr ⟨⟨hi,ht⟩,?_,hi⟩
    by_contra! hg
    have hu := (view he hd hc).past i hx (hg.trans_eq h₃)
    have hh := ((par0_spec _).mp ht).2.2 _ hp hx
    rw [e0_of_col hq] at hh;omega
  rintro (rfl|⟨h,hh,hi⟩)
  · exact ⟨⟨hl,hpar⟩,le_rfl,hl⟩
  exact ⟨h,h₁.le.trans hh,hi⟩

theorem read (he : N = P ++ tape X) (hd : Valid k X) (hc : Cons N ρ) (ha : Clear k N)
    (hp : 0 < P.length) (hp' : pos k < P.length) :
    (list N 0 P.length N.length).map (cnt N ρ 0) = X.map (fun L => Om (unit L)) := by
  induction X generalizing P with
  | nil =>
    have h : N.length = P.length := by rw [he];simp [tape]
    have hh : list N 0 P.length N.length = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by intro i hi;have := (mem.mp hi).2;omega)
    rw [hh];rfl
  | cons L X ih =>
    rw [cons,← List.append_assoc] at he
    have h := hd L (by simp)
    have ht := tag he h hc ha hp
    have hh := subscript h ht hc (ha.init.zero hc)
    have hz : col N P.length ≠ bump N 0 := by rw [ht.atCol,bump,e1_of_col ha.init.head];simp
    have hu : cnt N ρ 0 P.length = Om (unit L) := by
      rw [cnt,if_neg hz,if_neg (fun h => ha.no_upgrade hp' ht.parent h.1),(hc _ ht.lt).1,oRhs,hh,ht.kids,
        List.map_append,Layers.zero_prefix ht.zeros]
      exact sf_ot (isOT_om.mpr (Layers.single h).1)
    rw [roots he h hc ha hp,List.map_cons,hu,
      ih he (fun L h => hd L (by simp [h])) (hp.trans (lengths he).1) (hp'.trans (lengths he).1)]
    rfl


#print axioms read
end Horizontal
end Ytosk.Inverse.Incline

