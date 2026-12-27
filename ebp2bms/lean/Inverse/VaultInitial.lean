import Inverse.VaultSlopeGap

/-! # The initial groups before the last marker, with an arbitrary continuation -/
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

structure Initial (M : Mat) (k : Nat) : Prop where
  atom : Atomic M
  size : span k ≤ M.length
  pre : M.take (span k) = Mlen (span k)

namespace Initial
variable (h : Initial M k)
include h
theorem col' (hi : i < span k) : col M i = col (Mlen (span k)) i := by
  rw [← col_take _ hi,h.pre]

theorem ent (hi : i < span k) (r : Nat) : entry M r i = entry (Mlen (span k)) r i := by
  rw [← entry_take _ _ hi,h.pre]

theorem row1 (hi : i < span k) (hp : 0 < i) : entry M 1 i = 1 := by
  rw [h.ent hi,Mlen_e1 hi,if_neg hp.ne']

theorem par1 (hi : i < span k) (hp : 0 < i) : par M 1 i = some 0 := by
  rw [← par_take _ _ _ hi,h.pre]
  exact Mlen_par1 hi hp

theorem zero (hc : Cons M ρ) : ρ.v 0 = z := by
  have hh : 0 < span k := by unfold span; omega
  rw [(hc 0 (hh.trans_le h.size)).2,vRhs,h.ent hh,Mlen_e1 hh,if_pos rfl]; rfl


theorem kids (hi : i+1 < span k) (hpos : 0 < i) :
    children M i = children (Mlen (span k)) i := by
  rw [← h.pre,children_take,eq_comm,List.filter_eq_self]
  intro j hj
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  apply decide_eq_true
  by_contra hlt
  obtain ⟨_,he,hs⟩ := (par0_spec M).mp hp
  have hb := hs (span k-1) (by omega) (by omega)
  rw [h.ent (by omega : span k-1 < span k),Mlen_e0 (by omega),if_neg (by omega)] at hb
  have hv := h.atom.2 i hpos (by omega)
  unfold span at hb; omega

theorem old (hk : 0 < k) : isUpg M 1 ≠ true := by
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨i,_,hu⟩
  have he : upg M i = some 1 := by simpa using hu
  have hh : 4 < span k := by unfold span;omega
  by_cases hl : i+1 < span k
  · rw [← upg_take _ hl,h.pre] at he
    have hu : isUpg (Mlen (span k)) 1 = true := by
      rw [isUpg,List.any_eq_true]
      exact ⟨i,List.mem_range.mpr (by simp;omega),by simp [he]⟩
    have := Mlen_isUpg.mp hu;omega
  obtain ⟨_,_,_,_,hr⟩ := upg_spec he
  rcases hr with h'|⟨ha,_⟩
  · omega
  have := anc0_e0_lt (anc_between ha 4 (by decide) (by omega)) (by decide)
  rw [h.ent hh,h.ent (by omega : 1 < span k),Mlen_e0 hh,Mlen_e0 (by omega)] at this
  contradiction

theorem upgraded (hi : i < span k) (hp : 4 ≤ i) (hr : (i-1)%3 = 0) :
    isUpg M i = true := by
  unfold isUpg
  rw [List.any_eq_true]
  have ht := h.size
  refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
  have he : upg M (i-1) = some i := by
    rw [← upg_take _ (by omega : i-1+1 < span k),h.pre]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ i)] using
      Mlen_upg_D (show i-1+1 < span k by omega) (by omega) (by omega)
  simp [he]

theorem bumpA (hi : i+1 < span k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    col M (i+1) = bump M i := by
  rw [h.col' hi,← bump_take _ (by omega : i < span k),h.pre]
  exact (Mlen_col_eq_bump hi hp rfl).mpr hr

theorem subA (hc : Cons M ρ) (hi : i+2 < span k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    ρ.v i = sf (omega (sumN [one,omega (sumN ((children M (i+1)).map ρ.o))])) := by
  have hl : i < span k := by omega
  have he : entry M 2 i = 1 := by
    rw [h.ent hl,Mlen_e2 hl,if_neg hp.ne',if_neg (by omega)]
  rw [(hc i (hl.trans_le h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_neg one_ne_zero,
    h.par1 hl hp,vOpt,h.zero hc,add_z_left,h.kids (by omega : i+1 < span k) hp,
    Mlen_children_AB (by omega) hp (by omega),List.map_singleton,bumpTerm,if_pos (h.bumpA (i := i) (by omega) hp hr)]


theorem toppedA (hi : i+1 < span k) (hp : 0 < i) (hr : (i-1)%3 = 0) :
    topped M i = true := by
  rw [topped,h.kids hi hp,Mlen_children_AB hi hp (by omega)]
  simp [h.bumpA hi hp hr]

variable (d : Continuity.Seed k x)
include d
theorem outD (hc : Cons M ρ) (hi : i+1 < span k) (hp : 0 < i) (hr : (i-1)%3 = 2)
    {m : Nat} (hv : ρ.v (i+1) = tw x m) :
    ρ.o i = tw x (m+1) := by
  have hl : i < span k := by omega
  have he : entry M 2 i = 0 := by
    rw [h.ent hl,Mlen_e2 hl,if_neg hp.ne',if_pos hr]
  have hu : upg M i = some (i+1) := by
    rw [← upg_take _ hi,h.pre]
    exact Mlen_upg_D hi hp hr
  have hv' : ρ.v i = tw x m := by
    rw [(hc i (hl.trans_le h.size)).2,vRhs,h.row1 hl hp,he,if_neg one_ne_zero,if_pos rfl,
      h.par1 hl hp,vOpt,h.zero hc,add_z_left,hu]
    simp only [hv]
    have hh : last (tw x m) = tw x m := by
      obtain ⟨a,b,hx⟩ := d.single.2
      rw [hx]; cases m <;> rfl
    rw [hh,sf_ot (tw_ot d.single.1 m)]
  rw [(hc i (hl.trans_le h.size)).1,oRhs,hv',h.kids hi hp,
    Mlen_children_nil (.inr (.inl ⟨hp,hr⟩)),List.map_nil,sumN_nil]
  exact sf_ot (tw_ot d.single.1 (m+1))

theorem subs (hc : Cons M ρ) (hv : ρ.v (span k-1) = x) :
    ∀ m i, i + 3*m + 1 = span k → 0 < i → ρ.v i = tw x m := by
  intro m
  induction m with
  | zero =>
    intro i hi _
    rw [show i = span k-1 by omega,hv]; rfl
  | succ m ih =>
    intro i hi hp
    have h1 : i+1+1 < span k := by omega
    have ho := tw_ot d.single.1 (m+1)
    have hs : Single (tw x (m+1)) := ⟨ho,tw x m,z,rfl⟩
    rw [h.subA hc (i := i) (by omega) hp (by unfold span at hi; omega),
      h.kids (i := i+1) (by omega) (by omega),Mlen_children_AB h1 (by omega) (by unfold span at hi; omega),
      List.map_singleton,h.outD d hc (by omega) (by omega) (by unfold span at hi; omega)
        (ih _ (by omega) (by omega)),sumN_single ho,d.tower,
      sumN_one_cons_gt hs (tw_ge _ d.pos),sumN_single ho,d.tower,sf_ot ho]


theorem contribution (hk : 0 < k) (hc : Cons M ρ) (hv : ρ.v (span k-1) = x) :
    sumN ((children (Mlen (span k-1)) 0).map (cnt M ρ 0)) = tw x (k+1) := by
  have hw : 4 < span k := by unfold span;omega
  have h1 : ρ.o 1 = tw x (k+1) := by
    have hj := h.subs d hc hv k 1 (by unfold span; omega) (by decide)
    rw [(hc 1 (lt_of_lt_of_le (by omega : 1 < span k) h.size)).1,oRhs,hj,
      h.kids (by omega) (by decide : 0 < 1),Mlen_children_AB (by omega) (by decide) (by decide),
      List.map_singleton,cnt,if_pos (h.bumpA (by omega) (by decide) (by decide)),sumN_single rfl]
    exact sf_ot (tw_ot d.single.1 (k+1))
  obtain ⟨l,he,ht⟩ := Mlen_children_0 (show 2 ≤ span k-1 by omega)
  have hr : cnt M ρ 0 1 = ρ.o 1 := by
    have hh : col M 1 ≠ bump M 0 := by
      rw [h.col' (by omega),← bump_take M (by omega : 0 < span k),h.pre]
      exact Mlen_bump_root
    rw [cnt,if_neg hh,if_neg (fun g => h.old hk g.1)]
  rw [he,List.map_cons,hr,h1]
  apply sumN_cons_zeros (tw_ot d.single.1 (k+1))
  intro t ht'
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht'
  obtain ⟨h4,hb,hm⟩ := ht j hj
  have hu : isUpg M j = true := h.upgraded (by omega) h4 hm
  have hz := h.toppedA (by omega) (by omega : 0 < j) hm
  simp [cnt,hu,hz]
end Initial

#print axioms Initial.contribution
end Ytosk.Inverse.Incline

