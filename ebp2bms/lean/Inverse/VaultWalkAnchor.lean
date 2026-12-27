import Inverse.VaultWalkTie

/-! # Forward upgrades are bounded by the previous sibling of the target -/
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

def Twins (M : Mat) (ρ : Valn) :=
  ∀ m k j, k ∈ children M m → j ∈ children M m → k < j →
    (∀ e ∈ children M m, k < e → j ≤ e) → col M k = col M j →
    entry M 1 m < entry M 1 j → entry M 2 j = 1 → ρ.v j ≤ ρ.v k

structure Anchor (M : Mat) (j m k : Nat) : Prop where
  par : Ytosk.par M 1 j = some m
  left : k ∈ children M m
  right : j+1 ∈ children M m
  next : ∀ e ∈ children M m, k < e → j+1 ≤ e
  eq : col M k = col M (j+1)
  same : Ytosk.par M 1 k = some m
  shape : col M k = (entry M 0 m + 1, entry M 1 j, entry M 2 m + 1)
  above : Anc0 M k j
  earlier : k < j

theorem anchor (X : SInvX M) (hu : upg M j = some (j+1)) :
    ∃ m k, Anchor M j m k := by
  obtain ⟨m,hm,h₀⟩ := upg_target_par0 X.r0p hu
  obtain ⟨m',hm',_,hc,_⟩ := upg_spec hu
  rw [hm] at hm';cases hm'
  have hr := mem_children_iff.mpr ⟨upg_succ_lt hu,h₀⟩
  obtain ⟨k,hk,he,_,hn⟩ := jump_sib X.r0p hr (by simpa using hu)
  simp only [Nat.add_sub_cancel] at he
  have hle := AC2.sib_le_lt X.toSInv.sibDec hk hr (Nat.lt_succ_of_le he.1)
  have hpk := (mem_children_iff.mp hk).2
  have h₂ := X.z2 k
  have hm₂ := e2_of_col hc
  have h₁ := X.r1s k m hpk
  have hj := par1_entry_lt hm
  rw [hc,col_eq_entries,X.r0p _ _ hpk] at hle
  unfold colLe at hle;dsimp only at hle
  have hcol : col M k = col M (j+1) := by
    rw [hc,col_eq_entries,X.r0p _ _ hpk]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (by omega) (by omega))
  have hkj : k < j := lt_of_le_of_ne he.1 (fun h => by subst k;have := (upg_e12 hu).2;omega)
  exact ⟨m,k,hm,hk,hr,hn,hcol,par1_of_child hpk (by omega),hcol.trans hc,
    he.2.1 j he.1 le_rfl,hkj⟩

theorem Anchor.clear (hu : upg M j = some (j+1)) (ha : Anchor M j m k) (X : SInvX M) (hj : j ∈ children M i)
    (hn : ¬ (i ∈ children M k ∧ col M i = bump M k)) :
    ∀ b ∈ children M k, col M b = bump M k → ¬ Anc0 M b j := by
  intro b hb hbb hbj
  have hb₂ := e2_of_col hbb
  have hbj' : b ≠ j := by intro h;subst b;exact (upg_e12 hu).2 hb₂
  obtain ⟨d,hd,hdj⟩ := anc0_child hbj hbj'
  have hd' := mem_children_iff.mpr ⟨hdj.le.trans_lt (mem_children hj).2,hd⟩
  have hkd := (anc0_of_child hb).trans (anc0_of_child hd')
  have h₁ : entry M 1 k ≤ entry M 1 d := by
    rw [e1_of_col ha.shape]
    by_cases he : d = j
    · rw [he]
    exact (par1_facts ha.par).2.2.2 d ((anc0_of_child ha.left).trans hkd) hdj
      ((mem_children ha.left).1.trans_le hkd.le).ne' he
  have hl := (X.loc.2.2.2 k b d hb hbb hd' h₁).2.1
  have hdj' : d = j := by
    by_contra he
    obtain ⟨c,hc,hcj⟩ := anc0_child hdj he
    have hm := mem_children_iff.mpr ⟨hcj.le.trans_lt (mem_children hj).2,hc⟩
    rw [hl] at hm;contradiction
  subst d
  rw [(mem_children_iff.mp hj).2] at hd;cases hd
  exact hn ⟨hb,hbb⟩

#print axioms anchor
end Walk
end Ytosk.Inverse.Extension
