import Inverse.VaultWalkColumns
import Ytosk.V3T2SrcLeaf

/-! # An upgrade routed through a bump gives a strict inequality of subscripts -/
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

variable (h : Ready M ρ rk i)
include h

theorem grand_lt (hd : d < M.length) (hl : rk false d < rk true i)
    (h₁ : entry M 1 d ≠ 0) (h₂ : entry M 2 d ≠ 0)
    (hb : j ∈ children M d) (hbb : col M j = bump M d) (hk : k ∈ children M j) :
    ρ.v k < ρ.v d := by
  have ho (e) (he : e ∈ children M j) :=
    h.out e (mem_children he).2 ((((h.rank _ hd).2.2 h₁).2.2 h₂ j hb hbb e he).trans hl)
  have hv : ρ.v k < ρ.o k := by
    have hm := (mem_children hk).2
    have hr := (((h.rank _ hd).2.2 h₁).2.2 h₂ j hb hbb k hk).trans hl
    obtain ⟨y,hy⟩ := o_psi_sub h.cons hm
    rw [hy,sf_ot (h.sub k hm ((h.rank _ hm).1.trans hr))]
    exact (lt_Om_self _).trans_le (le_psi_sub le_rfl |>.trans (psi_le_psi_arg (z_le _)))
  have hs : ∀ t ∈ (children M j).map ρ.o, isOT t = true := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ho e he
  have hb' : ρ.o k ≤ bumpTerm M ρ d j := by
    rw [bumpTerm,if_pos hbb]
    exact (T2SrcLeaf.mem_le_sumN hs (List.mem_map.mpr ⟨k,hk,rfl⟩)).trans
      (T2SrcLeaf.self_le_omega (isOT_sumN _ hs))
  have ht : ∀ t ∈ one::(children M d).map (bumpTerm M ρ d), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact h.bumps hd hl h₁ h₂ e he
  have hot := isOT_sumN _ ht
  rw [(h.cons _ hd).2,vRhs,if_neg h₁,if_neg h₂,sf_ot (isOT_add (opt h hd hl) (isOT_omega hot))]
  exact (((hv.trans_le hb').trans_le (T2SrcLeaf.mem_le_sumN ht
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hb,rfl⟩)))).trans_le
    (T2SrcLeaf.self_le_omega hot)).trans_le (le_add_left_self (isOT_omega hot) _)

theorem end_guard (I : SInv M) (hi : entry M 2 i = 0)
    (hp : ColPath M f f') (hl : rk f.1 f.2 < rk true i) (hg : Guard M i f'.2) :
    Guard M i f.2 := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact hg
  | head hs _ ih =>
    have hd := (decreases h.rank hs).trans hl
    exact guard I hi hs hd (ih hd)

theorem along (X : SInvX M) (hi : entry M 2 i = 0) (hg : Guard M i j)
    (hd : entry M 1 d = entry M 1 i + 1) (hl : rk false d < rk true i)
    (hp : ColPath M (false,d) (false,j)) :
    ρ.v j ≤ ρ.v d ∧ (d ≠ j → entry M 2 d = 1 → ρ.v j < ρ.v d) := by
  suffices ∀ n d, rk false d = n → entry M 1 d = entry M 1 i + 1 →
      rk false d < rk true i → ColPath M (false,d) (false,j) →
      ρ.v j ≤ ρ.v d ∧ (d ≠ j → entry M 2 d = 1 → ρ.v j < ρ.v d) from this _ d rfl hd hl hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d hn hd hl hp
    rcases hp.cases_head with he|⟨c,hc,hp'⟩
    · cases he;exact ⟨le_rfl,fun he => (he rfl).elim⟩
    have hr := decreases h.rank hc
    cases hc with
    | @upgrade _ k hm h₁ h₂ hu =>
      have he := (upg_facts hu).choose_spec.2.2.1
      have hh := (ih _ (hr.trans_eq hn) k rfl (he.trans hd) (hr.trans hl) hp').1
      exact ⟨by rwa [upgraded h hm hl h₁ h₂ hu],by omega⟩
    | @bump _ b k J R K hm h₁ h₂ hch hb _ hk =>
      have hb' : b ∈ children M d := by simp [hch]
      have hk' : k ∈ children M b := by simp [hk]
      have hki : k ≠ i := by
        intro he;subst k;exact Nat.lt_irrefl _ (hr.trans hl)
      have hh := end_guard h X.toSInv hi hp' (hr.trans hl) hg
      have h₁k := (le1_window hh.2.2.1 hh.1).mp hh.2 k hh.1 (.refl _) hki
      have h₂b := e2_of_col hb
      have h₁b := e1_of_col hb
      change entry M 1 i < entry M 1 k at h₁k
      have := X.toSInv.z1c b k h₂b hk'
      have hnk := (X.loc.2.2.2 d b k hb' hb hk' (by omega)).2.1
      have hnil : CL M k = [] := by simp [CL,hnk]
      have hr' := (h.rank k (mem_children hk').2).1.trans hr
      have ht := (ih _ (hr'.trans_eq hn) k rfl (by omega) (hr'.trans hl) (skip hnil hp')).1
      have hv := ht.trans_lt (grand_lt h hm hl h₁ h₂ hb' hb hk')
      exact ⟨hv.le,fun _ _ => hv⟩

#print axioms along
end Walk
end Ytosk.Inverse.Extension
