import Inverse.OmegaTower

/-! # Subscripts and children in consecutive copies -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

namespace View
variable (v : View M p d r n t)
include v

theorem early (hi : i < n) : upg M (p+2+i) = some (p+1) := by
  have h := v.track
  have he := h.atCol (i+1) hi
  rw [← Nat.add_assoc] at he
  rw [upg,e1_of_col (h.atCol i hi.le),e2_of_col (h.atCol i hi.le),if_neg (by have := h.len;omega),
    h.first v.first hi.le]
  simp only [e0_of_col v.root,e2_of_col v.root]
  rw [if_neg (by simp [he]),h.skip _ hi.le,v.base,climb]
  · simp [v.tag_one,v.tag,e0_of_col v.tag,e0_of_col he];omega
  intro j hj
  simp [h.atCol _ hj.le]

theorem last_none (ht : t < M.length → entry M 2 t = 0) : upg M (p+2+n) = none := by
  have h := v.track
  have he := v.endAt
  rw [Option.eq_none_iff_forall_ne_some]
  intro j hu
  have hl := upg_succ_lt hu
  have hw := ht (by omega)
  have hx := v.stop (by omega)
  rw [he] at hw hx
  obtain ⟨m,hm,hj,_,_⟩ := upg_spec hu
  rw [h.first v.first le_rfl] at hm
  cases hm
  have hj' := par_lt _ _ _ _ hj
  rw [upg,if_neg (by rw [e1_of_col (h.atCol n le_rfl),e2_of_col (h.atCol n le_rfl)];omega),
    h.first v.first le_rfl] at hu
  simp only [e0_of_col v.root,e2_of_col v.root] at hu
  rw [if_neg (fun h => by have := e2_of_col h.2;omega),h.skip _ le_rfl,v.base,climb,
      if_neg (by simp [e0_of_col v.tag,hx]),v.north] at hu
  · exact hj'.not_ge (climb_le (par_lt M 0) _ _ _ hu)
  intro j hj
  simp [h.atCol _ hj.le]

theorem high_all (hi : p < i) (hl : i < t) : d+1 ≤ entry M 0 i := by
  rcases (show p+1 ≤ i by omega).eq_or_lt with rfl|h
  · exact (e0_of_col v.tag).symm.le
  rw [v.high h hl];omega

theorem kids (hh : ∀ i, t < i → i < M.length → d+1 < entry M 0 i) :
    children M p = (p+1)::(if t < M.length then [t] else []) := by
  have := v.track.len
  have := v.endAt
  have hg (i : Nat) (hi : p < i) (hl : i < M.length) : d+1 ≤ entry M 0 i := by
    rcases lt_trichotomy i t with h|rfl|h
    · exact v.high_all hi h
    · exact (v.stop hl).symm.le
    exact (hh _ h hl).le
  apply eq_of_sorted_mem _ _ (children_sorted _ _) (by split <;> simp;omega)
  intro i
  rw [children_between (by rw [e0_of_col v.root]) (by omega) le_rfl (by omega)
      (fun _ => e0_of_col v.tag) hg,List.mem_cons]
  constructor
  · rintro ⟨hi,hl,he⟩
    rcases (show p+1 ≤ i by omega).eq_or_lt with e|e
    · exact .inl e.symm
    rcases lt_trichotomy i t with h|rfl|h
    · rw [v.high e h] at he;omega
    · simp [hl]
    have := hh _ h hl;omega
  rintro (rfl|hi)
  · exact ⟨by omega,by omega,e0_of_col v.tag⟩
  split at hi
  · obtain rfl := List.mem_singleton.mp hi;exact ⟨by omega,by omega,v.stop (by omega)⟩
  contradiction

theorem after (hc : Cons M ρ) (hv : ρ.v p = natT r) (ht : t+1 < M.length)
    (he : col M t = (d+1,r+1,0)) (hs : entry M 0 (t+1) = d+2) : ρ.v t = natT (r+1) := by
  have := v.endAt
  have hp : par M 0 t = some p := by
    rw [par0_spec,e0_of_col he,e0_of_col v.root]
    exact ⟨by omega,by omega,fun _ => v.high_all⟩
  have hq : par M 1 t = some p := by
    rw [par,hp,climb,if_pos (by simp [e1_of_col v.root,e1_of_col he])]
  have hu : upg M t = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro j hu
    obtain ⟨m,hm,hj,_,_⟩ := upg_spec hu
    rw [hq] at hm;cases hm
    rw [upg,if_neg (by rw [e1_of_col he,e2_of_col he];omega),hq] at hu
    simp only [e0_of_col v.root] at hu
    rw [if_neg (fun h => by have := e0_of_col h.2;omega),hp] at hu
    exact (par_lt _ _ _ _ hj).not_ge (climb_le (par_lt M 0) _ _ _ hu)
  rw [(hc _ (by omega : t < M.length)).2,vRhs,e1_of_col he,e2_of_col he,if_neg (by omega),if_pos rfl,hq,vOpt,hv,hu]
  change sf (add _ one) = _
  rw [nat_succ,idx,sf_ot (isOT_natT _)]

theorem count (hc : Cons M ρ) (hv : ρ.v p = natT r)
    (ht : t < M.length → entry M 2 t = 0)
    (ho : isOT (tower wT (Om (idx r)) (n+1)) = true) :
    cnt M ρ p (p+1) = tower wT (Om (idx r)) (n+1) := by
  have h := v.track
  have hl := h.len
  have hh : col M (p+2) = (d+2,r+1,0) := h.atCol 0 (Nat.zero_le _)
  have hq : col M (p+2) ≠ bump M (p+1) := by rw [hh,bump];simp
  have hw : ρ.v (p+1) = wT := by
    rw [(hc _ (by omega : p+1 < M.length)).2,vRhs,e1_of_col v.tag,e2_of_col v.tag,
      if_neg (by omega),if_neg (by decide),v.tag_one,vOpt,hv,v.only,List.map_singleton,
      bumpTerm,if_neg hq]
    cases r <;> rfl
  have hv' (i : Nat) (hi : i < n) : ρ.v (p+2+i) = wT := by
    rw [(hc _ (by omega : p+2+i < M.length)).2,vRhs,e1_of_col (h.atCol i hi.le),
      e2_of_col (h.atCol i hi.le),if_neg (by omega),if_pos rfl,h.first v.first hi.le,vOpt,hv,v.early hi]
    simp only [hw]
    cases r <;> rfl
  have he : ρ.o (p+2+n) = Om (idx r) := by
    rw [(hc _ hl).1,oRhs,(hc _ hl).2,vRhs,e1_of_col (h.atCol n le_rfl),e2_of_col (h.atCol n le_rfl),
      if_neg (by omega),if_pos rfl,h.first v.first le_rfl,vOpt,hv,v.last_none ht,h.leaf,List.map_nil,sumN_nil]
    change sf (Om (sf (add _ one))) = _
    rw [nat_succ,idx,sf_ot (isOT_natT _)]
    exact sf_ot (Markers.tw_ot (isOT_natT _) 1)
  have hb := (isOT_psi_iff.mp ho).2.1
  have hn : topped M (p+1) = false := by rw [topped,v.only];simp [hq]
  rw [cnt,if_neg (by rw [v.tag,bump,e1_of_col v.root];simp),if_neg (by simp [hn]),
      (hc _ (by omega : p+1 < M.length)).1,oRhs,hw,v.only,List.map_singleton,
      Lift.clean (e2_of_col hh),h.value hc hv' he hb,sumN_single hb]
  exact sf_ot ho

end View
#print axioms View.count
#print axioms View.after
end Ytosk.Inverse.Index.OmegaTower
