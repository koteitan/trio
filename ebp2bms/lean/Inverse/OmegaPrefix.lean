import Inverse.OmegaShelf

/-! # Proper prefixes of a positive number of copies -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}

variable {j l m : Nat}

theorem peak_lt (hm : m < n) (hr : r ≤ k) : peak m r < peak n k := by
  have hx : StrictMono (fun i => peak i r) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h : Om (idx r) < psi wT (Om (idx r)) z := psi_lt_psi.mpr (.inl (Deep.idx_lt _))
    have hh := tower_rise (s := wT) h (i+1)
    rw [tower_move] at hh
    exact hh
  exact (hx hm).trans_le ((mono _).monotone hr)

theorem start (he : M = P ++ [(d,r,0),(d+1,r+1,1)]) (hc : Cons M ρ)
    (hv : ρ.v P.length = natT r) :
    ρ.o P.length = psi (natT r) Lift.W z := by
  let p := P.length
  have hl : M.length = p+2 := by simp [he,p]
  have hp : col M p = (d,r,0) := by rw [he];exact Blocks.col_right _ _ 0
  have hq : col M (p+1) = (d+1,r+1,1) := by rw [he];exact Blocks.col_right _ _ 1
  have h0 : par M 0 (p+1) = some p := by
    rw [par0_spec,e0_of_col hp,e0_of_col hq];exact ⟨by omega,by omega,by intros;omega⟩
  have h1 : par M 1 (p+1) = some p := by
    rw [par,h0,climb,if_pos (by simp [e1_of_col hp,e1_of_col hq])]
  have hk : children M p = [p+1] := by
    apply children_eq_of (by simp)
    intro j
    rw [List.mem_singleton]
    constructor
    · rintro ⟨hh,ht⟩;have := par_lt _ _ _ _ ht;omega
    rintro rfl;exact ⟨by omega,h0⟩
  have hu : isUpg M (p+1) = false := by
    simp only [isUpg,List.any_eq_false,List.mem_range]
    intro j hj
    suffices upg M j ≠ some (p+1) by simp [this]
    intro ht
    obtain ⟨q,hq,hq',_,h⟩ := upg_spec ht
    rw [h1] at hq';cases hq'
    have := par_lt _ _ _ _ hq
    rcases h with hh|⟨_,hh⟩ <;> omega
  have hv' : ρ.v (p+1) = wT := by
    rw [(hc _ (by omega : p+1 < M.length)).2,vRhs,e1_of_col hq,e2_of_col hq,
      if_neg (by omega),if_neg (by decide),h1,vOpt,show ρ.v p = natT r from hv,children_last_nil hl.symm]
    cases r <;> rfl
  change ρ.o p = _
  rw [(hc _ (by omega : p < M.length)).1,oRhs,show ρ.v p = _ from hv,hk,List.map_singleton,cnt,
    if_neg (by rw [hq,bump,e1_of_col hp];simp),if_neg (by simp [hu]),
    (hc _ (by omega : p+1 < M.length)).1,oRhs,hv',children_last_nil hl.symm,List.map_nil,sumN_nil]
  have ho : isOT Lift.W = true := by decide
  change sf (psi _ (sumN [sf Lift.W]) z) = _
  rw [sf_ot ho,sumN_single ho]
  exact sf_ot (isOT_psi_iff.mpr ⟨isOT_natT _,ho,rfl,z_le _,fun _ h =>
    comps_lt (plain 0) _ (comps_mono (z_le _) h)⟩)

theorem short (he : M = P ++ (cell d r n).take j)
    (hj : 0 < j) (hl : j ≤ (cell d r n).length) (hh : j = (cell d r n).length → 0 < k)
    (hc : Cons M ρ) (hv : ρ.v P.length = natT r) :
    ∃ y, Partial n r k y ∧ ρ.o P.length = psi (natT r) y z := by
  have hg : Lift.W < peak n (r+k) :=
    psi_lt_psi.mpr (.inr (.inl ⟨rfl,(valid n (r+k)).pos⟩))
  match j with
  | 0 => omega
  | 1 =>
    refine ⟨z,⟨rfl,by simp,(z_le _).trans_lt hg⟩,?_⟩
    have ht : P.length+1 = M.length := by rw [he,List.length_append];rfl
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,children_last_nil ht,List.map_nil,sumN_nil]
    exact sf_ot (isOT_om.mpr (isOT_natT _))
  | 2 =>
    refine ⟨Lift.W,⟨by decide,?_,hg⟩,start (d := d) he hc hv⟩
    intro h
    refine ⟨h,fun q hq => ?_⟩
    have he : q = Lift.W := List.mem_singleton.mp hq
    rw [he,← Normal.idx_succ]
    exact (Normal.small_node r z).asymm
  | m+3 =>
    have hm : m ≤ n := by simp [cell] at hl;omega
    have hx : (cell d r n).take (m+3) = cell d r m := by
      rw [cell,cell,List.take_append,List.take_of_length_le (by simp),List.length_cons,List.length_cons,
        List.length_nil,show m+3-(0+1+1) = m+1 by omega,rail,rail,← List.map_take,List.take_range,
        min_eq_left (by omega)]
    rw [hx] at he
    have he' : M = P ++ runs d r m (0+1) := by simpa [runs_next,show runs (d+1) (r+1) m 0 = [] from rfl] using he
    refine ⟨peak m r,⟨(valid _ _).ot,?_,?_⟩,read he' hc hv⟩
    · intro h
      refine ⟨h,fun q hq => ?_⟩
      rw [← Normal.idx_succ]
      exact ((Normal.small_node r z).trans_le ((mass _ _).mem _ hq)).asymm
    rcases hm.eq_or_lt with rfl|hm
    · exact mono _ (by have := hh (by simp [cell]);omega)
    exact peak_lt hm (by omega)

#print axioms short

theorem before (he : M = P ++ (runs d r n (k+1)).take j)
    (hj : 0 < j) (hl : j < (runs d r n (k+1)).length)
    (hc : Cons M ρ) (hv : ρ.v P.length = natT r) :
    ∃ y, Partial n r k y ∧ ρ.o P.length = psi (natT r) y z := by
  induction k generalizing d r P j with
  | zero =>
    rw [runs_next,show runs (d+1) (r+1) n 0 = [] from rfl,List.append_nil] at he hl
    exact short he hj hl.le (by omega) hc hv
  | succ k ih =>
    let L := cell d r n
    let R := runs (d+1) (r+1) n (k+1)
    rw [runs_next] at he hl
    by_cases h : j ≤ L.length
    · rw [List.take_append_of_le_length h] at he
      exact short he hj h (fun _ => Nat.succ_pos _) hc hv
    let A := P ++ L
    let m := j-L.length
    let Q := R.take m
    have hx : 0 < m := Nat.sub_pos_of_lt (by omega)
    have hm : m < R.length := by
      change j < (L++R).length at hl
      rw [List.length_append] at hl;unfold m;omega
    have hh : M = A ++ Q := by
      change M = P ++ (L ++ R).take j at he
      rw [List.take_append,List.take_of_length_le (by omega),← List.append_assoc] at he
      exact he
    have hu : M.length = A.length+m := by rw [hh,List.length_append,List.length_take,min_eq_left hm.le]
    have h0 : col Q 0 = (d+1,r+1,0) := by
      rw [show Q = R.take m from rfl,col_take _ hx]
      unfold R;rw [runs_next];rfl
    have h1 : col M A.length = (d+1,r+1,0) := by
      rw [hh];exact (Blocks.col_right _ _ 0).trans h0
    have v : View M P.length d r n A.length := view hh (fun _ => e0_of_col h0)
    have ht := v.track.len
    have hf : ρ.v A.length = natT (r+1) := by
      rcases (show 1 ≤ m from hx).eq_or_lt with e|e
      · have hp : par M 0 A.length = some P.length := by
          rw [par0_spec,e0_of_col h1,e0_of_col v.root]
          exact ⟨by have := v.endAt;omega,by omega,fun _ => v.high_all⟩
        have hq : par M 1 A.length = some P.length := by
          rw [par,hp,climb,if_pos (by simp [e1_of_col v.root,e1_of_col h1])]
        rw [(hc _ (by omega : A.length < M.length)).2,vRhs,e1_of_col h1,e2_of_col h1,
          if_neg (by omega),if_pos rfl,hq,vOpt,hv,upg,if_pos (.inr (.inr (by omega)))]
        change sf (add _ one) = _
        rw [nat_succ,idx,sf_ot (isOT_natT _)]
      apply v.after hc hv (by omega) h1
      rw [hh,Blocks.ent_right,show Q = R.take m from rfl,entry_take _ _ e]
      unfold R;rw [runs_next];rfl
    have hk := v.kids (by
      intro i hi hi'
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi.le
      rw [hh,Blocks.ent_right,show Q = R.take m from rfl,entry_take _ _ (by omega : t < m)]
      exact high (by omega) (by change t < R.length;omega))
    rw [if_pos (by omega)] at hk
    obtain ⟨x,hx',hx''⟩ := ih hh hx hm hf
    obtain ⟨y,hy,hy'⟩ := hx'.merge
    have hcnt : cnt M ρ P.length (P.length+1) = peak n r :=
      v.count hc hv (fun _ => e2_of_col h1) (peak_ot n r)
    refine ⟨_,hy,?_⟩
    rw [(hc _ (by omega : P.length < M.length)).1,oRhs,hv,hk,List.map_cons,List.map_singleton,
      hcnt,Lift.clean (e2_of_col h1),hx'',← List.singleton_append,sumN_snoc,sumN_single (peak_ot _ _)]
    change sf (psi _ (sf (add _ (node r x))) _) = _
    rw [add_eq_app hx'.order,sf_ot hx'.order]
    exact hy'

#print axioms before
theorem bound (hl : j < (expand (top n) (k+1)).length) :
    evaluate ((expand (top n) (k+1)).take j) < psi z (peak n k) z := by
  have hs := Sibling.take (i := j) (M := expand (top n) (k+1))
    ⟨.exp _ (top_data n).1.1,expand_ne_SRO (top_data n).1.1 _⟩
  rw [expand_top] at hl hs ⊢
  by_cases hj : j = 0
  · rw [hj,List.take_zero];exact z_lt_psi _ _ _
  let R := runs 0 0 n (k+1)
  let M := R.take j
  have hm : M.length = j := List.length_take.trans (min_eq_left hl.le)
  have ha : Atomic M := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rw [show M = R.take j from rfl,entry_take _ _ (by omega : i < j)]
    exact high hi (by omega)
  have h0 : col M 0 = (0,0,0) := by
    unfold M R;rw [col_take _ (by omega : 0 < j),runs_next];rfl
  have hc : Cons M (valuation M) := consistent hs.1 hs.2
  have hv : (valuation M).v 0 = z := by
    rw [(hc _ (by omega : 0 < M.length)).2,vRhs,if_pos (e1_of_col h0)]
  obtain ⟨y,hy,he⟩ := before (P := []) (show M = [] ++ R.take j from rfl)
    (by omega) hl hc hv
  change (valuation M).o 0 = psi z y z at he
  have hr := Forest.atom hc ha hs.1 hs.2 (by rw [he];exact hy.ot)
  rw [hr.value hs.1 hs.2,he]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,by simpa using hy.lt⟩)

#print axioms bound
end Ytosk.Inverse.Index.OmegaTower
