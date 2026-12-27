import Inverse.VaultWalkAnchor

/-! # Back to comparisons of adjacent equal columns in row two -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem Anchor.before (ha : Anchor M j m k) (h : Ready M ρ rk i) (I : SInv M)
    (ht : Twins M ρ) (hu : upg M j = some (j+1)) (hj : rk false j < rk true i) :
    ρ.v j ≤ ρ.v k := by
  have he := ha.eq.symm.trans ha.shape
  have hl := (mem_children ha.right).2
  have he' := e2_of_col he
  have hf := e1_of_col he
  have hm := par1_entry_lt ha.par
  rw [upgraded h (by omega) hj (upg_e12 hu).1
    (by have := (upg_e12 hu).2;have := I.z2 j;omega) hu]
  exact ht m k _ ha.left ha.right (by have := ha.earlier;omega) ha.next ha.eq
    (by omega) (by have := I.z2 (j+1);omega)

theorem Anchor.le (ha : Anchor M j m k) (h : Ready M ρ rk i) (X : SInvX M) (J : RowJ M)
    (ht : Twins M ρ) (hu : upg M j = some (j+1)) (hl : rk false j < rk true i)
    (hj : j ∈ children M q) (hn : ¬ (q ∈ children M k ∧ col M q = bump M k))
    (hd : Anc0 M k d) (hdq : Anc0 M d q) (hr : rk false d < rk true i) : ρ.v j ≤ ρ.v d := by
  have I := X.toSInv
  have h₁ := (mem_children hj).1
  have hs := spine_of I.r0p I.z2 I.bumpE2 J h (mem_children hj).2 ha.par ha.same ha.shape
    (ha.clear hu X hj hn) d hd (hdq.trans (anc0_of_child hj)) (hdq.le.trans_lt h₁).ne
  exact (ha.before h I ht hu hl).trans (hs.2 hr)

theorem next_le (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hdj : d < j) (hu : upg M j = some (j+1)) :
    ρ.v j ≤ ρ.v d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨m,k,ha⟩ := anchor X hu
  have hd' := cl_mem_children hd
  have hj' := cl_mem_children hj
  have hpd := (mem_children_iff.mp hd').2
  have hpj := (mem_children_iff.mp hj').2
  have hki := anc0_par ha.above ha.earlier.ne hpj
  have hkd := hki.trans (anc0_of_child hd')
  have hke := e1_of_col ha.shape
  have hh := AC2.sib_le_lt X.toSInv.sibDec hd' hj' hdj
  rw [col_eq_entries,col_eq_entries,X.r0p _ _ hpj,X.r0p _ _ hpd] at hh
  unfold colLe at hh;dsimp only at hh
  have he : entry M 1 j ≤ entry M 1 d := by omega
  have hne : ¬ (i ∈ children M k ∧ col M i = bump M k) := by
    rintro ⟨hi,hb⟩
    have hl := (X.loc.2.2.2 k i d hi hb hd' (by omega)).2.2.1
    obtain ⟨A,hA⟩ := List.getLast?_eq_some_iff.mp hl
    have hs := children_sorted M i
    rw [hA] at hj' hs
    rcases List.mem_append.mp hj' with hm|hm
    · exact hdj.not_gt ((List.pairwise_append.mp hs).2.2 _ hm d (by simp))
    exact hdj.ne (List.mem_singleton.mp hm).symm
  have hm := (mem_children hd').2
  have hkv := (h.child hj).1
  have hdv := (h.child hd).1
  rcases lt_or_eq_of_le he with hlt|he
  · obtain ⟨n,hn,_,hkn⟩ := par1_near hkd
      (hki.le.trans_lt (mem_children hd').1).ne (by omega)
    have hni := anc0_par (anc0_of_par M 1 n d hn) (par_lt _ _ _ _ hn).ne hpd
    have hn' := (((h.rank d hm).2.2 (by omega)).1 n hn).trans hdv
    exact (ha.le h X J ht hu hkv hj' hne hkn hni hn').trans
      (h.higher _ _ _ le_rfl hdv hm (by omega) hn).le
  have h₂ : entry M 2 d = 0 := by
    by_contra h₂
    have := row_two hs hd h₂
    have := (forward hs hj' hu).1
    omega
  have hpm : par M 1 d = some m := by
    rw [par1_find,ancL_eq hpd,← he,← ancL_eq hpj,← par1_find]
    exact ha.par
  have h₁ : entry M 1 d ≠ 0 := by rw [← he];exact (upg_e12 hu).1
  have hkd' := hki.le.trans_lt (mem_children hd').1
  have hk' := anc_between ha.above (d+1) (by omega) (by omega)
  have hk₀ := anc0_e0_lt hk' (by omega)
  have := e0_of_col ha.shape
  have hdU := upg_of_anc_target (by have := (mem_children hj').2;omega) h₁ h₂ hpm ha.same
    (by rw [ha.shape,he]) hkd hkd'.ne (by omega)
  rw [upgraded h hm hdv h₁ h₂ hdU]
  exact ha.before h X.toSInv ht hu hkv

#print axioms next_le
end Walk
end Ytosk.Inverse.Extension
