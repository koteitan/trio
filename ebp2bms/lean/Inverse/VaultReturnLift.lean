import Inverse.VaultReturnReentry

/-! # Translated returns with a nonzero middle row

Adapt the internal transport of Ytosk.V3ReturnShift to blocks with
bottom entry zero at their root. A parent in the middle row or a
backward upgrade may now be external. Values at those references
are the only additional inputs to the evaluation induction.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF ReturnTree
open Principal (standard)
variable {M N : Mat} {i k s a b x y : Nat} {ρ σ : Valn} {rk : Bool → Nat → Nat}

structure BranchEnd (M : Mat) (i s : Nat) : Prop where
  len : i+s = M.length
  bottom : entry M 2 i = 0
  tree : ∀ a, a < s → Anc0 M i (i+a)

structure Lift (M N : Mat) (i k s : Nat) : Prop where
  left : BranchEnd M i s
  right : BranchEnd N k s
  depth : ∀ a, a < s → entry M 0 (i+a) + entry N 0 k = entry N 0 (k+a) + entry M 0 i
  mid : ∀ a, a < s → entry M 1 (i+a) = entry N 1 (k+a)
  bot : ∀ a, a < s → entry M 2 (i+a) = entry N 2 (k+a)

namespace Lift
variable (H : Lift M N i k s)
include H

theorem flip : Lift N M k i s :=
  ⟨H.right,H.left,fun a ha => (H.depth a ha).symm,
    fun a ha => (H.mid a ha).symm,fun a ha => (H.bot a ha).symm⟩

theorem parent (ha : a < s) (hp : par M 0 (i+a) = some (i+b)) :
    par N 0 (k+a) = some (k+b) := by
  obtain ⟨hl,hd,hw⟩ := (par0_spec _).mp hp
  have := H.depth a ha
  have := H.depth b (by omega)
  apply (par0_spec _).mpr
  refine ⟨by omega, by omega, ?_⟩
  intro j hj hj'
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  have := H.depth u (by omega)
  have := hw (i+u) (by omega) (by omega)
  omega

theorem ancestor (ha : a < s) (h : Anc0 M (i+b) (i+a)) :
    Anc0 N (k+b) (k+a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases he : b = a
    · subst b; exact .refl _
    obtain ⟨p,hp,hu⟩ := anc0_par_exists h (by omega)
    have := hu.le
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ p by omega)
    have := par_lt _ _ _ _ hp
    exact .step (H.parent ha hp) (ih u (by omega) (by omega) hu)

theorem weak (ha : a < s) (hp : par M 1 (i+a) = some (i+b)) :
    par N 1 (k+a) = some (k+b) := by
  obtain ⟨h,hl,he,hw⟩ := par1_facts hp
  apply (par1_some_iff _ _ _).mpr
  refine ⟨mem_ancL_of_anc (H.ancestor ha h) (by omega),?_,?_⟩
  · rwa [← H.mid a ha,← H.mid b (by omega)]
  intro j hj hjb
  have := mem_ancL_lt hj
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
  have hu := H.flip.ancestor ha (anc0_of_mem_ancL hj)
  have hbu : Anc0 M (i+b) (i+u) := by
    rcases anc0_total h hu with h'|h'
    · exact h'
    · have := h'.le; omega
  rw [← H.mid a ha,← H.mid u (by omega)]
  exact hw _ hbu hu (by omega) (by omega)

theorem shape (ha : a < s) (hb : b < s) {m : Nat} (hm : m < s)
    (hc : col M (i+b) = (entry M 0 (i+m)+1,entry M 1 (i+a),entry M 2 (i+m)+1)) :
    col N (k+b) = (entry N 0 (k+m)+1,entry N 1 (k+a),entry N 2 (k+m)+1) := by
  rw [col_eq_entries] at hc ⊢
  simp only [Prod.mk.injEq] at hc ⊢
  rw [← H.mid a ha,← H.mid b hb,← H.bot b hb,← H.bot m hm]
  have := H.depth m hm
  have := H.depth b hb
  exact ⟨by omega,hc.2⟩

theorem upgrade (ha : a < s) (hu : upg M (i+a) = some (i+b)) :
    upg N (k+a) = some (k+b) := by
  have := H.left.len
  have := H.right.len
  have := upg_succ_lt hu
  have hb : b < s := by have := upg_lt (by omega) hu; omega
  obtain ⟨m,hp,hq,hc,hcase⟩ := upg_spec hu
  have hle : i ≤ m := by
    have hpar := par0_of_upgshape hq (e0_of_col hc)
    have hn : i ≠ i+b := by
      intro he
      have h₂ := upg_target_e2 hu
      rw [← he,H.left.bottom] at h₂
      omega
    exact (anc0_par (H.left.tree b hb) hn hpar).le
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hle
  have := par_lt _ _ _ _ hp
  have hq' := H.weak hb hq
  have hp' := H.weak ha hp
  have hc' := H.shape ha hb (by omega) hc
  have ⟨h1,h2⟩ := upg_e12 hu
  rw [H.mid a ha] at h1
  rw [H.bot a ha] at h2
  unfold upg
  rw [if_neg (by omega),hp']
  dsimp only
  rcases hcase with he | ⟨han,hl⟩
  · have he' : k+a+1 = k+b := by omega
    rw [he',if_pos ⟨hq',hc'⟩]
  have hnext := upg_climb_e0 hu (by omega)
  have hn : entry N 0 (k+b) < entry N 0 (k+a+1) := by
    rw [Nat.add_assoc] at hnext ⊢
    have := H.depth (a+1) (by omega)
    have := H.depth b hb
    omega
  have hd := e0_of_col hc'
  rw [if_neg (fun h => by have := e0_of_col h.2; omega), upgClimb_find, find?_dec (ancL_pairwise _ _)]
  have hA := H.ancestor ha han
  refine ⟨mem_ancL_of_anc hA (by omega),?_,?_⟩
  · simp only [decide_eq_true_eq]
    exact ⟨hq',hc',hn⟩
  intro j hj hlt
  simp only [decide_eq_false_iff_not, not_and]
  intro _ he
  have := anc0_e0_lt (anc_between hA j hlt.le (mem_ancL_lt hj).le) hlt.ne
  have := e0_of_col he
  omega

theorem used (_ha : a < s) (hp : 0 < a) (hu : isUpg M (i+a) = true) :
    isUpg N (k+a) = true := by
  unfold isUpg at *
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at *
  obtain ⟨j,hj,h⟩ := hu
  have := upg_le h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have := H.left.len
  have := H.right.len
  exact ⟨k+b, by omega, H.upgrade (by omega) h⟩

theorem bump_iff (ha : a < s) (hb : b < s) :
    col M (i+b) = bump M (i+a) ↔ col N (k+b) = bump N (k+a) := by
  rw [col_eq_entries,col_eq_entries,bump,bump,H.mid a ha,H.mid b hb,H.bot b hb]
  have := H.depth a ha
  have := H.depth b hb
  simp only [Prod.mk.injEq]
  exact and_congr (by omega) Iff.rfl

theorem kids (_ha : a < s) :
    ∃ L : List Nat, (∀ u ∈ L, u < s) ∧ children M (i+a) = L.map (i + ·) ∧
      children N (k+a) = L.map (k + ·) := by
  have each {P : Mat} {p : Nat} (h : BranchEnd P p s) :
      children P (p+a) = ((List.range s).filter
        (fun u => decide (par P 0 (p+u) = some (p+a)))).map (p + ·) := by
    apply filter_range_window h.len.le
    intro x hx
    have hpar : par P 0 x = some (p+a) := of_decide_eq_true hx
    have hlt := par_lt _ _ _ _ hpar
    have hlen := anc0_lt_len (anc0_of_par P 0 _ _ hpar) hlt.ne
    have := h.len
    omega
  rw [each H.left, each H.right]
  refine ⟨_,fun _ hu => List.mem_range.mp (List.mem_filter.mp hu).1,rfl,?_⟩
  congr 1
  apply List.filter_congr
  intro u hu
  have hul := List.mem_range.mp hu
  exact decide_eq_decide.mpr ⟨H.flip.parent hul,H.parent hul⟩

theorem top (ha : a < s) : topped M (i+a) = topped N (k+a) := by
  obtain ⟨L,hl,hm,hn⟩ := H.kids ha
  unfold topped
  rw [hm,hn,List.getLast?_map,List.getLast?_map]
  cases hu : L.getLast? with
  | none => rfl
  | some u =>
    simp only [Option.map_some]
    simp only [H.bump_iff ha (hl u (List.mem_of_getLast? hu))]

theorem contributes (ha : a < s) (hb : b < s) (hpos : 0 < b) :
    Counted M (i+a) (i+b) ↔ Counted N (k+a) (k+b) := by
  unfold Counted
  rw [H.top hb, Bool.eq_iff_iff.mpr (show isUpg M (i+b) = true ↔ isUpg N (k+b) = true from
    ⟨H.used hb hpos,H.flip.used hb hpos⟩)]
  exact and_congr (not_congr (H.bump_iff ha hb)) Iff.rfl


/-- An external call from the first block is read at the same
column of the other matrix. -/
def Outside (M N : Mat) (i k s : Nat) (ρ σ : Valn) :=
  ∀ a, a < s → ∀ x, x < i →
    (par M 1 (i+a) = some x → par N 1 (k+a) = some x ∧ ρ.v x = σ.v x) ∧
    (upg M (i+a) = some x → upg N (k+a) = some x ∧ ρ.v x = σ.v x)

theorem values (hm : Cons M ρ) (hn : Cons N σ) (hr : Rk M rk)
    (ext : Outside M N i k s ρ σ) (back : Outside N M k i s σ ρ)
    (ha : a < s) : ρ.o (i+a) = σ.o (k+a) ∧ ρ.v (i+a) = σ.v (k+a) := by
  classical
  have il := H.left.len
  have kl := H.right.len
  have aux (n : Nat) (u : Nat) (hu : u < s) :
      (rk true (i+u) < n → ρ.o (i+u) = σ.o (k+u)) ∧
      (rk false (i+u) < n → ρ.v (i+u) = σ.v (k+u)) := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      have hi : i+u < M.length := by omega
      have hk : k+u < N.length := by omega
      obtain ⟨ho,hc,hv⟩ := hr _ hi
      obtain ⟨L,hl,hL,hR⟩ := H.kids hu
      have mem (j) (hj : j ∈ L) : i+j ∈ children M (i+u) := by
        rw [hL]; exact List.mem_map_of_mem hj
      constructor
      · intro hlt
        rw [(hm _ hi).1,(hn _ hk).1,oRhs,oRhs,(ih u hu).2 (by omega),
          hL,hR,List.map_map,List.map_map]
        congr 3
        apply List.map_congr_left
        intro j hj
        have := (mem_children (mem _ hj)).1
        simp only [Function.comp_apply,cnt_eq_ite]
        simp only [← H.contributes hu (hl _ hj) (by omega)]
        split
        · rename_i h
          have := hc _ (mem _ hj) h.1 h.2
          exact (ih j (hl _ hj)).1 (by omega)
        · rfl
      · intro hlt
        rw [(hm _ hi).2,(hn _ hk).2,vRhs,vRhs,← H.mid u hu,← H.bot u hu]
        by_cases h1 : entry M 1 (i+u) = 0
        · simp only [h1,if_true]
        obtain ⟨hp,hup,hb⟩ := hv h1
        have hpar : vOpt ρ (par M 1 (i+u)) = vOpt σ (par N 1 (k+u)) := by
          cases he : par M 1 (i+u) with
          | none =>
            cases he' : par N 1 (k+u) with
            | none => rfl
            | some p =>
              by_cases h : p < k
              · rw [(back _ hu p h).1 he' |>.1] at he;contradiction
              obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
              rw [H.flip.weak hu he'] at he; contradiction
          | some p =>
            by_cases h : p < i
            · obtain ⟨eq,hv⟩ := (ext _ hu p h).1 he
              rw [eq]; exact hv
            obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
            have := par_lt _ _ _ _ he
            have := hp _ he
            rw [H.weak hu he]
            exact (ih j (by omega)).2 (by omega)
        rw [if_neg h1, if_neg h1, hpar]
        by_cases h2 : entry M 2 (i+u) = 0
        · rw [if_pos h2,if_pos h2]
          cases he : upg M (i+u) with
          | none =>
            cases he' : upg N (k+u) with
            | none => rfl
            | some p =>
              by_cases h : p < k
              · rw [(back _ hu p h).2 he' |>.1] at he;contradiction
              obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
              rw [H.flip.upgrade hu he'] at he; contradiction
          | some p =>
            by_cases h : p < i
            · obtain ⟨eq,hv⟩ := (ext _ hu p h).2 he
              rw [eq]
              simp only [hv]
            obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
            have := upg_lt hi he
            have := hup h2 _ he
            rw [H.upgrade hu he]
            simp only [(ih j (by omega)).2 (by omega)]
        rw [if_neg h2,if_neg h2,hL,hR,List.map_map,List.map_map]
        congr 5
        apply List.map_congr_left
        intro j hj
        simp only [Function.comp_apply,bumpTerm]
        simp only [← H.bump_iff hu (hl _ hj)]
        split
        · rename_i he
          obtain ⟨K,hbnd,hK,hK'⟩ := H.kids (hl _ hj)
          rw [hK,hK',List.map_map,List.map_map]
          congr 2
          apply List.map_congr_left
          intro v hv'
          have hmem : i+v ∈ children M (i+j) := by rw [hK];exact List.mem_map_of_mem hv'
          have := hb h2 _ (mem _ hj) he _ hmem
          exact (ih v (hbnd _ hv')).1 (by omega)
        · rfl
  have := (hr (i+a) (by omega)).1
  have hu := aux (rk true (i+a)+1) a ha
  exact ⟨hu.1 (by omega),hu.2 (by omega)⟩

end Lift

variable {m : Nat}
theorem path_of_depth (h : i ≤ x)
    (hh : ∀ j, i < j → j ≤ x → entry M 0 i < entry M 0 j) : Anc0 M i x := by
  induction x,h using Nat.le_induction with
  | base => exact .refl _
  | succ x hx ih => exact anc0_next (ih (fun j hj h => hh j hj (by omega))) (hh _ (by omega) le_rfl)

theorem translated (f : First M i k) (hik : i < k) (hl : k+s = M.length)
    (hi : entry M 2 i = 0) (hk : entry M 2 k = 0) (he : Aligned M i k s) :
    Lift M (M.take (i+s)) k i s := by
  have hs : 0 < s := by have := anc0_lt_len f.path hik.ne;omega
  have h := deep_left f hik he
  refine ⟨⟨hl,hk,?_⟩,⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,
    ?_,?_,?_⟩
  · intro a ha
    apply path_of_depth (by omega)
    intro j hj hj'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    have := (he u (by omega)).1
    have := h (i+u) (by omega) (by omega)
    omega
  · intro a ha
    apply path_of_depth (by omega)
    intro j hj hj'
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact h j hj (by omega)
  · intro a ha
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact (he a ha).1.symm
  · intro a ha
    rw [entry_take M 1 (by omega)]
    exact (he a ha).2.1.symm
  · intro a ha
    rw [entry_take M 2 (by omega)]
    exact (he a ha).2.2.symm

theorem earlier_path (ha : Anc0 M i y) (hb : Anc0 M x y) (hx : x ≤ i) : Anc0 M x i := by
  rcases anc0_total ha hb with h|h
  · exact (le_antisymm hx h.le) ▸ Anc0.refl _
  exact h

section
variable (H : Lift M (M.take (i+s)) k i s) (f : First M i k) (hik : i < k)
include H f hik

theorem external_parents (hs : standard M) (ha : a < s) (hx : x < i) :
    par M 1 (k+a) = some x ↔ par (M.take (i+s)) 1 (i+a) = some x := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hm := H.mid a ha
  rw [entry_take M 1 (by omega)] at hm
  have right := anc0_of_take (H.right.tree a ha)
  have left := f.path.trans (H.left.tree a ha)
  have eq {b c} (hb : b < i) (hc : c < i)
      (hp : par M 1 (k+a) = some b) (hq : par M 1 (i+a) = some c) : b = c := by
    have hb' := earlier_path left (anc0_of_par M 1 _ _ hp) hb.le
    have hc' := earlier_path right (anc0_of_par M 1 _ _ hq) hc.le
    obtain ⟨v,hv,hle,_⟩ := par1_near (hb'.trans right) (by omega) (by rw [← hm];exact par1_entry_lt hp)
    obtain ⟨w,hw,hle',_⟩ := par1_near (hc'.trans left) (by omega) (by rw [hm];exact par1_entry_lt hq)
    rw [hq] at hv
    rw [hp] at hw
    cases hv;cases hw;omega
  rw [par_take M 1 _ (by omega)]
  constructor
  · intro hp
    have := par1_entry_lt hp
    obtain ⟨b,hb⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (i+a))
    have hbi : b < i := by
      by_contra! h
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have hb' := H.flip.weak (b:=r) ha (by rw [par_take M 1 _ (by omega),hb])
      rw [hp] at hb'
      cases hb';omega
    rwa [eq hx hbi hp hb]
  intro hq
  have := par1_entry_lt hq
  obtain ⟨b,hb⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (k+a))
  have hbk : b < k := by
    by_contra! h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have hb' := H.weak ha hb
    rw [par_take M 1 _ (by omega),hq] at hb'
    cases hb';omega
  rwa [← eq (f.weak (H.left.tree a ha) hb hbk) hx hb hq]

omit H f hik in
private theorem move_upgrade {u v : Nat} (hs : standard M) (hx : x < i)
    (hu : Anc0 M i u) (hv : Anc0 M i v) (hv' : Anc0 M i (v+1))
    (hl : v+1 < M.length) (hm : entry M 1 u = entry M 1 v)
    (hb : entry M 2 u = entry M 2 v)
    (hp : ∀ m, m < i → par M 1 u = some m → par M 1 v = some m)
    (h : upg M u = some x) : upg M v = some x := by
  have := hu.le
  have := hv.le
  obtain ⟨m,hmu,hmx,hc,he|⟨ha,_⟩⟩ := upg_spec h
  · omega
  have hxi := earlier_path hu ha hx.le
  have hz := (sInvXJ_std hs.1 hs.2).1.z2 u
  obtain ⟨h1,h2⟩ := upg_e12 h
  rw [hm] at hc
  apply upg_of_anc_target hl (by omega) (by omega)
    (hp m ((par_lt _ _ _ _ hmx).trans hx) hmu) hmx hc (hxi.trans hv) (by omega)
  rw [← e0_of_col hc]
  exact anc0_e0_lt (hxi.trans hv') (by omega)

theorem external_upgrade (hs : standard M) (ha : a < s) (hx : x < i) :
    upg M (k+a) = some x ↔ upg (M.take (i+s)) (i+a) = some x := by
  have hl := H.left.len
  by_cases h : a+1 < s
  · rw [upg_take M (by omega)]
    have hm := H.mid a ha
    have hb := H.bot a ha
    rw [entry_take M 1 (by omega)] at hm
    rw [entry_take M 2 (by omega)] at hb
    have parEq (m) (hn : m < i) := external_parents H f hik hs ha hn
    simp only [par_take M 1 (i+a) (by omega : i+a < i+s)] at parEq
    have hr := anc0_of_take (H.right.tree a ha)
    have hr' := anc0_of_take (H.right.tree (a+1) h)
    have hk := f.path.trans (H.left.tree a ha)
    have hk' := f.path.trans (H.left.tree (a+1) h)
    exact ⟨move_upgrade hs hx hk hr hr' (by omega) hm hb fun m hn => (parEq m hn).mp,
      move_upgrade hs hx hr hk hk' (by omega) hm.symm hb.symm fun m hn => (parEq m hn).mpr⟩
  have := H.right.len
  constructor <;> intro he <;> have := upg_succ_lt he <;> omega

theorem outside (hs : standard M) (hv : Prior M) :
    Lift.Outside M (M.take (i+s)) k i s (valuation M) (valuation (M.take (i+s))) ∧
    Lift.Outside (M.take (i+s)) M i k s (valuation (M.take (i+s))) (valuation M) := by
  have := H.left.len
  constructor
  · intro a ha x hx
    constructor
    · intro hp
      have hxi := f.weak (H.left.tree a ha) hp hx
      have eq := (external_parents H f hik hs ha hxi).mp hp
      exact ⟨eq,(read_prefix hs hv (by omega) (by omega) (by omega) (.inl eq)).symm⟩
    intro hu
    have hxi := f.upgrade (sInvXJ_std hs.1 hs.2).1.toSInv (H.left.tree a ha) hu hx
    have eq := (external_upgrade H f hik hs ha hxi).mp hu
    exact ⟨eq,(read_prefix hs hv (by omega) (by omega) (by omega) (.inr eq)).symm⟩
  intro a ha x hx
  exact ⟨fun hp => ⟨(external_parents H f hik hs ha hx).mpr hp,
    read_prefix hs hv (by omega) (by omega) (by omega) (.inl hp)⟩,
    fun hu => ⟨(external_upgrade H f hik hs ha hx).mpr hu,
    read_prefix hs hv (by omega) (by omega) (by omega) (.inr hu)⟩⟩
end

variable {t : Nat}

theorem synced_return (hs : standard M) (hv : Prior M) (f : First M i k) (hik : i < k)
    (hi : entry M 2 i = 0) (hk : entry M 2 k = 0) (hl : k+t ≤ M.length)
    (he : Aligned M i k t) : Synced M i k t := by
  intro s hst u hus
  have ht := Sibling.take (i:=k+s) hs
  have len : (M.take (k+s)).length = k+s := by rw [List.length_take];omega
  have hp : Prior (M.take (k+s)) := by
    intro a ha
    rw [List.take_take,min_eq_left (by omega)]
    exact hv a (by omega)
  have keep {x y} (hy : y ≤ k) (h : Anc0 M x y) : Anc0 (M.take (k+s)) x y :=
    (anc0_congr_le (B:=k) (fun _ h => par_take M 0 _ (by omega : _ < k+s)) hy).mpr h
  have f' : First (M.take (k+s)) i k := by
    refine ⟨keep le_rfl f.path,?_,?_,?_⟩
    · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact f.low
    · intro a hia hak hai hne
      have := hak.le
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact f.high a (anc0_of_take hia) (anc0_of_take hak) hai hne
    obtain ⟨d,hd,hne,hdp⟩ := f.middle
    exact ⟨d,keep (par_lt _ _ _ _ hdp).le hd,hne,by rw [par_take M 0 _ (by omega),hdp]⟩
  have hh : Aligned (M.take (k+s)) i k s := by
    intro a hu
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 1 (by omega),entry_take M 1 (by omega),
      entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact he a (by omega)
  have H := translated f' hik len.symm (by rw [entry_take M 2 (by omega),hi])
    (by rw [entry_take M 2 (by omega),hk]) hh
  obtain ⟨ext,back⟩ := outside H f' hik ht hp
  have ht' := Sibling.take (i:=i+s) ht
  obtain ⟨ho,hv'⟩ := H.values (consistent ht.1 ht.2) (consistent ht'.1 ht'.2)
    (Classical.choose_spec (rk_std ht.1 ht.2)) ext back hus
  rw [List.take_take,min_eq_left (by omega)] at ho hv'
  exact ⟨ho.symm,hv'.symm⟩

#print axioms Lift.values
#print axioms outside
#print axioms synced_return
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
