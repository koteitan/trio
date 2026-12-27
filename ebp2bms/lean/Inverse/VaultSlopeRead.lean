import Inverse.VaultSlopeKids

/-! # Every copy contributes the same tower, independently of its finite subscript -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

theorem at_one (L : List (Mat × T)) : Layers.base L 1 = unit L := by simp [Layers.base,mulT]

theorem absorb (d : Placed k L) (r j : Nat) :
    add (natT j) (last (tw (Layers.base L 1) r)) = tw (Layers.base L 1) r := by
  have hh : one < tw (Layers.base L 1) r := tw_ge r (Layers.base_pos d 0)
  have hs : Single (tw (Layers.base L 1) r) := by
    cases r with
    | zero => rw [tw,at_one];exact Layers.single d
    | succ r => exact ⟨high_ot d _ _,_,_,rfl⟩
  obtain ⟨_,a,c,h⟩ := hs
  rw [h] at hh ⊢
  cases j with
  | zero => rfl
  | succ j =>
    change add (psi z z (natT j)) (psi a c z) = _
    rw [add_psi_psi,if_pos (show psi z z z < psi a c z from hh)]

namespace Panel
variable (b : Panel M k p j L ρ) (d : Placed k L) (hc : Cons M ρ) (hv : ρ.v p = natT j)
include b

theorem bump (hi : i ∈ starts (p+span k) L) : col M i = Ytosk.bump M (offset p k) := by
  rw [b.view.cols i hi,Ytosk.bump,e0_of_col (b.acol le_rfl),e1_of_col (b.acol le_rfl)]
  congr 1; omega


theorem zeros : ∀ u ∈ (starts (p+span k) L).map (cnt M ρ (offset p k)), u = z := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  rw [cnt,if_pos (b.bump hi)]

theorem tail_arg :
    sumN ((children M (offset p k)).map (cnt M ρ (offset p k))) = z := by
  rw [b.last_kids]
  simpa using Layers.zero_prefix b.zeros []

theorem topped_last : topped M (offset p k) = true := by
  rw [topped,b.last_kids]
  split
  · rfl
  rename_i he
  simp [b.bump (List.mem_of_getLast? he)]

include d hc hv


theorem final_sub : ρ.v (offset p k) = Layers.base L 1 := by
  rw [(hc _ (b.limit le_rfl)).2,vRhs,e1_of_col (b.acol le_rfl),e2_of_col (b.acol le_rfl),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA le_rfl,vOpt,hv,b.last_kids]
  have hh : (starts (p+span k) L).map (bumpTerm M ρ (offset p k)) =
      (L.map Prod.snd).map omega := by
    rw [← b.view.sums,List.map_map]
    exact List.map_congr_left fun i hi => by rw [bumpTerm,if_pos (b.bump hi)]; rfl

  rw [hh]
  change sf (add (natT j) (unit L)) = _
  have ha := absorb d 0 j
  have hl : last (Layers.base L 1) = unit L := Layers.last_base d 0
  rw [tw,hl] at ha
  rw [ha,sf_ot (Layers.base_ot d 1)]

omit d in
theorem diagonal (hi : i < k) {x : T} (ho : isOT x = true) (ha : add (natT j) (last x) = x)
    (he : ρ.v (offset p (i+1)) = x) :
    ρ.o (offset p i+2) = psi x z z := by
  have hl : offset p i+2 < M.length := by
    have := b.limit (show i+1 ≤ k from hi)
    unfold offset at *; omega
  have hp := b.parentD hi
  have hd : ρ.v (offset p i+2) = x := by
    rw [(hc _ hl).2,vRhs,e1_of_col (b.dcol hi),e2_of_col (b.dcol hi),
      if_neg (Nat.succ_ne_zero _),if_pos rfl,hp,vOpt,hv,b.upgradeD hi]
    simp only [he,ha,sf_ot ho]
  rw [(hc _ hl).1,oRhs,hd,b.kidsD hi,List.map_nil,sumN_nil]
  exact sf_ot (tw_ot ho 1)

theorem advance (hi : i < k) (r : Nat) (he : ρ.v (offset p (i+1)) = tw (Layers.base L 1) r) :
    ρ.v (offset p i) = high L r 1 := by
  have ha := absorb d r j
  have hd : ρ.o (offset p i+2) = high L r 1 :=
    b.diagonal hc hv hi (tw_ot (Layers.base_ot d _) _) ha he
  have hs : Single (high L r 1) := ⟨high_ot d _ _,⟨_,_,rfl⟩⟩
  rw [(hc _ (b.limit hi.le)).2,vRhs,e1_of_col (b.acol hi.le),e2_of_col (b.acol hi.le),
    if_neg (Nat.succ_ne_zero _),if_neg one_ne_zero,b.parentA hi.le,vOpt,hv,b.kids hi,List.map_singleton,bumpTerm,if_pos (b.bumpA hi),b.kidsB hi,List.map_singleton,
    hd,sumN_single hs.1,high_fixed d,sumN_one_cons_gt hs ((by decide : one < Om one).trans
      (high_gt d _ _)),sumN_single hs.1,high_fixed d,show add (natT j) (high L r 1) = high L r 1 from absorb d (r+1) j,sf_ot hs.1]

theorem sub {r : Nat} (hi : i+r = k) : ρ.v (offset p i) = tw (Layers.base L 1) r := by
  induction r generalizing i with
  | zero =>
    rw [show i = k by omega]; exact b.final_sub d hc hv
  | succ r ih => exact b.advance d hc hv (by omega) r (ih (by omega))


theorem front : ρ.o (offset p 0) = high L k 1 := by
  rw [(hc _ (b.limit (Nat.zero_le k))).1,oRhs,b.sub d hc hv (Nat.zero_add k)]
  cases k with
  | zero => rw [b.tail_arg]; exact sf_ot (high_ot d _ _)
  | succ k =>
    rw [b.kids (Nat.zero_lt_succ _),List.map_singleton,cnt,if_pos (b.bumpA (Nat.zero_lt_succ _)),
      sumN_single rfl]
    exact sf_ot (high_ot d _ _)

theorem contribution : sumN (((List.range (k+1)).map (offset p)).map (cnt M ρ p)) = high L k 1 := by
  have he : col M (offset p 0) ≠ Ytosk.bump M p := by
    rw [b.acol (Nat.zero_le _),Ytosk.bump,e1_of_col b.root]; simp
  have ht : cnt M ρ p (offset p 0) = high L k 1 := by
    rw [cnt,if_neg he,if_neg (fun g => b.first_free g.1),b.front d hc hv]
  rw [List.range_succ_eq_map,List.map_cons,List.map_cons,ht]
  apply sumN_cons_zeros (high_ot d _ _)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv'
  have hi' := List.mem_range.mp hi
  have hu := b.upgraded hi'
  have hh : topped M (offset p (i+1)) = true := by
    rcases Nat.eq_or_lt_of_le (show i+1 ≤ k from hi') with hl|hl
    · rw [hl];exact b.topped_last
    rw [topped,b.kids hl]; simp [b.bumpA hl]
  simp [cnt,hu,hh]

end Panel
#print axioms Panel.contribution
end Ytosk.Inverse.Incline

