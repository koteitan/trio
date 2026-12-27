import Inverse.VaultWalkHigh

/-! # Classify every high row-two subscript before the current output -/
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

theorem narrow (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hq : q ∈ children M m) (h₁ : entry M 1 m < entry M 1 q) (h₂ : entry M 2 q = 1)
    (hr : rk false q < rk true i) : Narrow (ρ.v m) (ρ.v q) := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  suffices ∀ n q, rk false q = n → q ∈ children M m →
      entry M 1 m < entry M 1 q → entry M 2 q = 1 →
      rk false q < rk true i → Narrow (ρ.v m) (ρ.v q) from this _ q rfl hq h₁ h₂ hr
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h₁ h₂ hr
    have hm := (mem_children hq).2
    have hp := par1_of_child (mem_children_iff.mp hq).2 h₁
    have h₃ : entry M 1 q ≠ 0 := by omega
    have h₄ : entry M 2 q ≠ 0 := by omega
    have hrm := (((h.rank q hm).2.2 h₃).1 _ hp).trans hr
    let F := bumpTerm M ρ q
    have hsum := isOT_sumN (one :: (children M q).map F) (by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · rfl
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
      exact h.bumps hm hr h₃ h₄ d hd)
    rw [(h.cons _ hm).2,vRhs,if_neg h₃,if_neg h₄,
      sf_ot (isOT_add (opt h hm hr) (isOT_omega hsum)),hp]
    have hl : lev (ρ.v m) ≤ ρ.v m := by
      by_cases hz : ρ.v m = z
      · rw [hz];exact le_rfl
      exact (lev_lt_of_ne_z hz).le
    apply add_narrow hl
    apply omega_narrow hsum
    apply sum_narrow (L:=[one]) (F:=F) (children_sorted M q)
    · intro t ht';rw [List.mem_singleton.mp ht'];exact ⟨rfl,z_le _⟩
    intro d hd
    refine ⟨h.bumps hm hr h₃ h₄ d hd,?_⟩
    unfold F bumpTerm
    split
    · rename_i hb
      have ho (k) (hk : k ∈ children M d) :=
        ((h.rank q hm).2.2 h₃).2.2 h₄ d hd hb k hk
      have hot (k) (hk : k ∈ children M d) := h.out k (mem_children hk).2 ((ho k hk).trans hr)
      have hv (k) (hk : k ∈ children M d) := (h.rank _ (mem_children hk).2).1.trans (ho k hk)
      have hc (k) (hk : k ∈ children M d) (hg : entry M 1 k < entry M 1 q) :
          lev (ρ.o k) ≤ ρ.v m := by
        obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children hk).2
        rw [hy,sf_ot (h.sub _ (mem_children hk).2 ((hv k hk).trans hr))]
        exact low h hs ht hrm hq hd hb hk ((hv k hk).trans hr) hg
      have hsum' := isOT_sumN ((children M d).map ρ.o) (by
        intro t ht'
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
        exact hot _ hk)
      constructor
      · apply omega_narrow hsum'
        apply sum_narrow (L:=[]) (F:=ρ.o) (children_sorted M d) (by simp)
        intro k hk
        refine ⟨hot k hk,?_⟩
        rcases lt_or_ge (entry M 1 k) (entry M 1 q) with hk'|hk'
        · exact ⟨.inl (hc k hk hk'),fun hl' => (hl'.not_ge (hc k hk hk')).elim⟩
        refine ⟨high h X hq h₁ hd hb hk ((hv k hk).trans hr) hk' ?_,
          fun _ => (X.loc.2.2.2 q d k hd hb hk hk').2.2.1⟩
        intro g hg hg₁ hg₂ hrg
        have hl' := hrg.trans (hv k hk)
        exact ih _ (hl'.trans_eq hn) g rfl hg hg₁ hg₂ (hl'.trans hr)
      intro hh
      by_contra hne
      apply hh.not_ge
      apply (lev_omega_le _).trans
      apply low_sum
      intro t ht'
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht'
      exact ⟨hot k hk,hc _ hk (lt_of_not_ge fun hh' => hne (X.loc.2.2.2 q d k hd hb hk hh').2.2.2)⟩
    exact ⟨.inl (z_le _),fun hl' => (T.not_lt_z _ hl').elim⟩

#print axioms narrow
end Walk
end Ytosk.Inverse.Extension

