import Inverse.VaultWalkExcess

/-! # Locate an excessive component in an actual grandchild -/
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

structure Below (s b : T) : Prop where
  whole : s < b
  each : ∀ t ∈ summands b, s < t

theorem Below.down (hh : Below s b) (hl : t ≤ s) : Below t b :=
  ⟨hl.trans_lt hh.whole,fun q hq => hl.trans_lt (hh.each q hq)⟩

theorem from_grand (h : Ready M ρ rk i) (hq : q ∈ children M i)
    (h₁ : entry M 1 i < entry M 1 q) (h₂ : entry M 2 q = 1)
    (hr : rk false q < rk true i) (hs : Below (ρ.v q) b)
    (hx : Excess (ρ.v i) b (ρ.v q)) :
    ∃ d k, d ∈ children M q ∧ col M d = bump M q ∧ k ∈ children M d ∧
      rk true k < rk false q ∧ Excess (ρ.v i) b (ρ.o k) := by
  have hm := (mem_children hq).2
  have hp := par1_of_child (mem_children_iff.mp hq).2 h₁
  have h₃ : entry M 1 q ≠ 0 := by omega
  have h₄ : entry M 2 q ≠ 0 := by omega
  let L := one :: (children M q).map (bumpTerm M ρ q)
  have hs' (t) (ht : t ∈ L) : isOT t = true := by
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hm hr h₃ h₄ d hd
  have ho := isOT_sumN L hs'
  have hv : ρ.v q = add (ρ.v i) (omega (sumN L)) := by
    rw [(h.cons _ hm).2,vRhs,if_neg h₃,if_neg h₄,
      sf_ot (isOT_add (opt h hm hr) (isOT_omega ho)),hp]
    rfl
  have hl := hs.down ((T2SrcLeaf.self_le_omega ho).trans ((le_add_left_self (isOT_omega ho)
    (ρ.v i)).trans_eq hv.symm))
  obtain ⟨x,hx,hb⟩ := hx
  rw [hv] at hx
  rcases comps_add _ _ _ _ hx with hx|hx
  · rw [comps_nil_of_le (h.sub _ h.size (h.rank _ h.size).1) le_rfl] at hx;contradiction
  obtain ⟨t,ht,he⟩ := excess_sum hs' (excess_omega ho hl.whole hl.each ⟨x,hx,hb⟩)
  have ht' := hl.down (T2SrcLeaf.mem_le_sumN hs' ht)
  rcases List.mem_cons.mp ht with rfl|ht
  · obtain ⟨_,hx,hb⟩ := he
    exact ((z_le _).trans_lt hs.whole).not_ge (hb.trans_eq (comps_one_eq hx)) |>.elim
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  by_cases hh : col M d = bump M q
  · have hr' (k) (hk : k ∈ children M d) :=
      ((h.rank q hm).2.2 h₃).2.2 h₄ d hd hh k hk
    have hg (u) (hu : u ∈ (children M d).map ρ.o) : isOT u = true := by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
      exact h.out k (mem_children hk).2 ((hr' k hk).trans hr)
    rw [bumpTerm,if_pos hh] at he ht'
    have ht'' := ht'.down (T2SrcLeaf.self_le_omega (isOT_sumN _ hg))
    obtain ⟨u,hu,hx'⟩ := excess_sum hg
      (excess_omega (isOT_sumN _ hg) ht''.whole ht''.each he)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    exact ⟨d,k,hd,hh,hk,hr' _ hk,hx'⟩
  rw [bumpTerm,if_neg hh] at he
  obtain ⟨_,hx,_⟩ := he
  contradiction

#print axioms from_grand
end Walk
end Ytosk.Inverse.Extension

