import Inverse.VaultSeedLowInside

/-! # Read the index of a sibling through its last high grandchild -/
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

theorem Link.value (hs : standard M) (hg : Good3 M (valuation M))
    (h : Link M r d j) :
    (valuation M).v d = psi ((valuation M).v j) z z := by
  let ρ := valuation M
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have hc := consistent hs.1 hs.2
  obtain ⟨hd,h₁,hj,b,k,hb,he,hk,hh,hu⟩ := h
  have hm := (mem_children hd).2
  have hrm := (mem_children hd).1.trans hm
  have H : Ready M ρ rk r := ⟨hc,hr,hrm,fun _ h _ => hg.ot_v _ h,fun _ h _ => hg.ot_o _ h⟩
  have hl := ranked X hr hd h₁
  have hp := par1_of_child (mem_children_iff.mp hd).2 h₁
  have h₂ := X.toSInv.bumpE2 _ _ hb he
  have h₃ : entry M 1 d ≠ 0 := by omega
  have h₄ : entry M 2 d ≠ 0 := by omega
  obtain ⟨hk₂,hn,hkl,hbl⟩ := X.loc.2.2.2 d b k hb he hk hh
  obtain ⟨K,hK⟩ := List.getLast?_eq_some_iff.mp hkl
  obtain ⟨B,hB⟩ := List.getLast?_eq_some_iff.mp hbl
  have hi := (mem_children hk).2
  have hi' := (hr _ hi).1.trans ((((hr _ hm).2.2 h₃).2.2 h₄ b hb he k hk).trans hl)
  have hv : ρ.v r < ρ.v j := by
    have h₅ := (upg_facts hu).choose_spec.2.2.1
    have hl' := (((hr _ hi).2.2 (by omega : entry M 1 k ≠ 0)).2.1 hk₂ j hu).trans hi'
    exact H.higher _ _ _ le_rfl hl' (mem_children hj).2 (by omega)
      (par1_of_child (mem_children_iff.mp hj).2 (by omega))
  have ha (u c) (hu : u ∈ children M d) (he' : col M u = bump M d) (hc' : c ∈ children M u)
      (hlo : entry M 1 c < entry M 1 d) : isOT (ρ.o c) = true ∧ lev (ρ.o c) ≤ ρ.v r := by
    have hr' := (mem_children hc').2
    have hrc := (hr _ hr').1.trans ((((hr _ hm).2.2 h₃).2.2 h₄ _ hu he' _ hc').trans hl)
    obtain ⟨y,hy⟩ := o_psi_sub hc hr'
    refine ⟨hg.ot_o _ hr',?_⟩
    unfold ρ
    rw [hy,sf_ot (hg.ot_v _ hr'),lev_psi]
    have huc := (mem_children hc').1
    have hdu := (mem_children hu).1
    have hck : c < k := by
      by_cases heu : u = b
      · subst u
        have hm : c ∈ K ++ [k] := hK ▸ hc'
        rcases List.mem_append.mp hm with hm|hm
        · exact (sib_order (children_sorted _ _) hK).1 c hm
        have heq := List.mem_singleton.mp hm
        subst c;omega
      have hm : u ∈ B ++ [b] := hB ▸ hu
      have hub := (sib_order (children_sorted _ _) hB).1 u
        ((List.mem_append.mp hm).resolve_right (fun h => heu (List.mem_singleton.mp h)))
      suffices c < b from this.trans (mem_children hk).1
      by_contra! hbc
      exact hdu.not_ge (anc0_par (anc_between (anc0_of_child hc') b hub.le hbc) hub.ne
        (mem_children_iff.mp hb).2).le
    have hdk := (anc0_of_child hb).trans (anc0_of_child hk)
    exact low_inside H hs (anc_between hdk (c+1) (by omega) hck) (hr _ hrm).1 hd hu he' hc' hrc hlo
  have hq : bumpTerm M ρ d b = psi (ρ.v j) z z := by
    have ho : ρ.o k = psi (ρ.v j) z z := by
      rw [← upgraded H hi hi' (upg_e12 hu).1 hk₂ hu]
      exact o_nochild hc hi hn (hg.ot_v _ hi)
    rw [bumpTerm,if_pos he,hK,List.map_append,List.map_singleton,ho]
    apply high_end _ (hg.ot_v _ (mem_children hj).2) hv
    intro t ht
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp ht
    have hcm : c ∈ children M b := by simp [hK,hm]
    apply ha _ _ hb he hcm
    by_contra! hle
    have heq := Option.some.inj ((X.loc.2.2.2 _ _ _ hb he hcm hle).2.2.1.symm.trans hkl)
    have hs := children_sorted M b
    rw [hK] at hs
    exact ((List.pairwise_append.mp hs).2.2 c hm k (by simp)).ne heq
  have hy : omega (sumN (one::(children M d).map (bumpTerm M ρ d))) = psi (ρ.v j) z z := by
    rw [hB,List.map_append,List.map_singleton,hq,← List.cons_append]
    apply high_end _ (hg.ot_v _ (mem_children hj).2) hv
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rfl,z_le _⟩
    obtain ⟨u,hum,rfl⟩ := List.mem_map.mp ht
    have hum' : u ∈ children M d := by simp [hB,hum]
    refine ⟨isOT_bumpTerm hg _ _,?_⟩
    unfold bumpTerm
    split
    · rename_i hb'
      apply (lev_omega_le _).trans
      apply low_sum
      intro t ht
      obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp ht
      apply ha _ _ hum' hb' hcm
      by_contra! hle
      have heq := Option.some.inj ((X.loc.2.2.2 _ _ _ hum' hb' hcm hle).2.2.2.symm.trans hbl)
      have hs := children_sorted M d
      rw [hB] at hs
      exact ((List.pairwise_append.mp hs).2.2 u hum b (by simp)).ne heq
    exact z_le _
  change ρ.v d = _
  rw [(H.cons _ hm).2,vRhs,if_neg h₃,if_neg h₄,hp,hy]
  change sf (add (ρ.v r) (psi (ρ.v j) z z)) = _
  rw [add_eq_right_of_head_lt,sf_ot (isOT_psi_zz (hg.ot_v _ (mem_children hj).2))]
  cases hx : ρ.v r with
  | z => exact z_lt_psi _ _ _
  | psi a b c =>
    rw [hx] at hv
    exact psi_lt_psi_z_iff.mpr (.inl ((lev_lt_of_ne_z (by simp : psi a b c ≠ z)).trans hv))

#print axioms Link.value

end Indirect
end Ytosk.Inverse.ThirdRow

