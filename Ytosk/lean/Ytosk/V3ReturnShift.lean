import Ytosk.V3SibSeq
import Ytosk.V3T0Sh3
import Ytosk.V3S1T0

/-! # Equal evaluations of translated terminal subtrees

The roots can be at different depths and the two matrices can have unrelated
prefixes. A zero middle entry prevents a reference from leaving the subtree.
-/
namespace Ytosk.ReturnTree
open T
variable {M N : Mat} {i k s a b x y : Nat} {ρ σ : Valn} {rk : Bool → Nat → Nat}

structure Closed (M : Mat) (i s : Nat) : Prop where
  len : i + s = M.length
  zero : entry M 1 i = 0
  tree : ∀ a, a < s → Anc0 M i (i+a)

/-- Equal columns up to a common vertical translation in the first row. -/
structure Shift (M N : Mat) (i k s : Nat) : Prop where
  left : Closed M i s
  right : Closed N k s
  depth : ∀ a, a < s → entry M 0 (i+a) + entry N 0 k = entry N 0 (k+a) + entry M 0 i
  mid : ∀ a, a < s → entry M 1 (i+a) = entry N 1 (k+a)
  bot : ∀ a, a < s → entry M 2 (i+a) = entry N 2 (k+a)

theorem Closed.inside (h : Closed M i s) (ha : a < s)
    (hp : par M 1 (i+a) = some x) : i ≤ x := by
  obtain ⟨ha',hl,he,hw⟩ := par1_facts hp
  by_contra hn
  have hi := h.tree a ha
  have hxi : Anc0 M x i := by
    rcases anc0_total ha' hi with h'|h'
    · exact h'
    · have := h'.le; omega
  have hz : i ≠ i+a := by intro h'; rw [← h', h.zero] at he; omega
  have := hw i hxi hi (by omega) hz
  have := h.zero
  omega

theorem Closed.upInside (h : Closed M i s) (ha : a < s)
    (hu : upg M (i+a) = some x) : i < x := by
  obtain ⟨p,hp,hq,_⟩ := upg_facts hu
  exact (h.inside ha hp).trans_lt (par_lt _ _ _ _ hq)

namespace Shift
variable (H : Shift M N i k s)
include H

theorem flip : Shift N M k i s :=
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
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (H.left.inside ha hp)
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
  have hnext : entry M 0 (i+b) < entry M 0 (i+a+1) := by
    unfold upg at hu
    split at hu
    · contradiction
    rw [hp] at hu
    dsimp only at hu
    split at hu
    · injection hu; omega
    rw [upgClimb_find] at hu
    have hh := (find?_dec (ancL_pairwise _ _)).mp hu
    simp only [decide_eq_true_eq] at hh
    exact hh.2.1.2.2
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
  have each {P : Mat} {p : Nat} (h : Closed P p s) :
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

/-- The comparison is valid even for nonstandard intermediate terms.
Only the left evaluation needs a ranking. -/
theorem values (hm : Cons M ρ) (hn : Cons N σ) (hr : Rk M rk)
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
              obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (H.right.inside hu he')
              rw [H.flip.weak hu he'] at he; contradiction
          | some p =>
            obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (H.left.inside hu he)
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
              obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (H.right.upInside hu he').le
              rw [H.flip.upgrade hu he'] at he; contradiction
          | some p =>
            obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (H.left.upInside hu he).le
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

end Shift

private theorem tree_of_depth (h : i ≤ x)
    (hh : ∀ j, i < j → j ≤ x → entry M 0 i < entry M 0 j) : Anc0 M i x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases h.eq_or_lt with he|hl
    · subst x; exact .refl _
    obtain ⟨p,hp⟩ := par0_exists ⟨i,hl,hh x hl le_rfl⟩
    obtain ⟨hpx,_,hw⟩ := (par0_spec _).mp hp
    have hip : i ≤ p := by
      by_contra hn
      exact (hh x hl le_rfl).not_ge (hw i (by omega) hl)
    exact .step hp (ih p hpx hip (fun j hj hj' => hh j hj (by omega)))

/-- Test the columns in M directly. The block may overlap its copy. -/
def Aligned (M : Mat) (i k s : Nat) : Prop :=
  ∀ u, u < s →
    entry M 0 (i+u) + entry M 0 k = entry M 0 (k+u) + entry M 0 i ∧
    entry M 1 (i+u) = entry M 1 (k+u) ∧ entry M 2 (i+u) = entry M 2 (k+u)

theorem aligned_shift (ha : Anc0 M i k) (h : i < k) (hz : entry M 1 i = 0)
    (hs : 0 < s) (hl : k+s = M.length) (he : Aligned M i k s) :
    Shift M (M.take (i+s)) k i s := by
  have hs0 : entry M 1 k = 0 := by simpa [hz] using (he 0 hs).2.1.symm
  have hd := anc0_e0_lt ha h.ne
  have high (j) (hj : i < j) (hj' : j < M.length) : entry M 0 i < entry M 0 j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hc : j ≤ k
      · exact anc0_interval ha j hj hc
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
      have := ih (i+u) (by omega) (by omega) (by omega)
      have := (he u (by omega)).1
      omega
  refine ⟨⟨hl,hs0,?_⟩,⟨by rw [List.length_take];omega,by rw [entry_take _ _ (by omega),hz],?_⟩,
    ?_,?_,?_⟩
  · intro a hlt
    apply tree_of_depth (by omega)
    intro j hj hj'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    have := (he u (by omega)).1
    have := high (i+u) (by omega) (by omega)
    omega
  · intro a hlt
    apply tree_of_depth (by omega)
    intro j hj hj'
    rw [entry_take _ _ (by omega),entry_take _ _ (by omega)]
    exact high j hj (by omega)
  · intro a hlt
    rw [entry_take _ _ (by omega),entry_take _ _ (by omega)]
    exact (he a hlt).1.symm
  · intro a hlt
    rw [entry_take _ _ (by omega)]
    exact (he a hlt).2.1.symm
  · intro a hlt
    rw [entry_take _ _ (by omega)]
    exact (he a hlt).2.2.symm

/-- The equal-length comparison holds with equality for every translated
return at middle level zero. The part following k can be arbitrarily long. -/
theorem aligned_eq (sm : Std M) (nm : M ≠ SRO) (ha : Anc0 M i k) (h : i < k)
    (hz : entry M 1 i = 0) (hk : k < M.length)
    (he : Aligned M i k (M.length-k)) (hm : Cons M ρ)
    (hn : Cons (M.take (M.length-(k-i))) σ) : ρ.o k = σ.o i := by
  obtain ⟨r,hr⟩ := rk_std sm nm
  rw [show M.length-(k-i) = i+(M.length-k) by omega] at hn
  have H := aligned_shift ha h hz (by omega) (by omega) he
  exact (H.values hm hn hr (a := 0) (by omega)).1

#print axioms Shift.values
#print axioms aligned_eq
end Ytosk.ReturnTree
