import Inverse.VaultSeedLinked

/-! # Every index path between high siblings is a chain of links -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

theorem follow (H : Ready M ρ rk r) (X : SInvX M) (hi : entry M 2 r = 0)
    (hg : Guard M r q) (hq : entry M 2 q = 1)
    (hd : d ∈ children M r) (h₁ : entry M 1 d = entry M 1 r + 1)
    (h₂ : entry M 2 d = 1) (hl : rk false d < rk true r)
    (hp : ColPath M (false,d) (false,q)) : d = q ∨ Chain M r q d := by
  suffices ∀ n d, rk false d = n → d ∈ children M r → entry M 1 d = entry M 1 r + 1 →
      entry M 2 d = 1 → rk false d < rk true r → ColPath M (false,d) (false,q) →
      d = q ∨ Chain M r q d from this _ d rfl hd h₁ h₂ hl hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hd h₁ h₂ hl hp
    rcases hp.cases_head with he|⟨c,hc,hp'⟩
    · cases he;exact .inl rfl
    right
    have hr := decreases H.rank hc
    cases hc with
    | upgrade => omega
    | @bump _ b k J R K hm _ _ hch hb _ hk =>
      have hb' : b ∈ children M d := by simp [hch]
      have hk' : k ∈ children M b := by simp [hk]
      have hki : k ≠ r := by intro he;subst k;exact Nat.lt_irrefl _ (hr.trans hl)
      have hh := end_guard H X.toSInv hi hp' (hr.trans hl) hg
      have h₁k := (le1_window hh.2.2.1 hh.1).mp hh.2 k hh.1 (.refl _) hki
      change entry M 1 r < entry M 1 k at h₁k
      have he := e1_of_col hb
      have := X.toSInv.z1c b k (e2_of_col hb) hk'
      obtain ⟨hk₂,hnk,_⟩ := X.loc.2.2.2 d b k hb' hb hk' (by omega)
      have hnil : CL M k = [] := by simp [CL,hnk]
      have hkm := (mem_children hk').2
      have hr' := (H.rank k hkm).1.trans hr
      rcases (skip hnil hp').cases_head with heq|⟨g,hg',hp''⟩
      · cases heq;omega
      have hr'' := (decreases H.rank hg').trans hr'
      cases hg' with
      | bump => omega
      | @upgrade _ j _ _ _ hu =>
        have heq := par1_same_of_eq hkm (mem_children_iff.mp hk').2 (by omega : entry M 1 k = entry M 1 b)
          (t_bump_par1 hb' hb (par1_of_child (mem_children_iff.mp hd).2 (by omega)))
        obtain ⟨m,hpm,hj,hjk,_⟩ := upg_facts hu
        rw [heq] at hpm;cases hpm
        have hjm := mem_children_iff.mpr ⟨upg_lt hkm hu,hj⟩
        have hj₂ : entry M 2 j = 1 := by
          obtain ⟨_,_,_,hc,_⟩ := upg_spec hu
          have := e2_of_col hc;have := X.z2 j;omega
        have hf : Link M r d j := ⟨hd,by omega,hjm,b,k,hb',hb,hk',by omega,hu⟩
        rcases ih _ (hr''.trans_eq hn) j rfl hjm (by omega) hj₂ (hr''.trans hl) hp'' with rfl|ht
        · exact .last hf
        exact .cons hf ht

#print axioms follow

end Indirect
end Ytosk.Inverse.ThirdRow

