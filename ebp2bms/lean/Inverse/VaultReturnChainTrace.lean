import Inverse.VaultReturnChainTarget

/-! # Evaluation of a candidate through an arbitrary chain

At an earlier offset the candidate is already an actual upgrade
in the intermediate prefix. At the same offset use the previous
return recursively. In both cases its target stays untopped.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Candidate.realize (hs : standard M) (hv : Prior M) (hl : x+1+1 < M.length)
    (hc : Candidate M x b (entry M 0 (x+1))) :
    (valuation (M.take (x+1+1))).v x = (valuation M).v b ∧
    topped (M.take (x+1)) b ≠ true := by
  obtain ⟨h₁,h₂,⟨m,hp,hq,he⟩,ha,hb,hn⟩ := hc
  have hu : upg M x = some b :=
    upg_of_anc_target (by omega) h₁ h₂ hp hq he ha hb.ne (by rwa [← e0_of_col he])
  have hu' := (upg_take M (by omega : x+1 < x+1+1)).trans hu
  have ht := Sibling.take (i:=x+1+1) hs
  have hg := (hv _ hl).1.1
  have hx : x < (M.take (x+1+1)).length := by rw [List.length_take];omega
  have hz : entry (M.take (x+1+1)) 2 x = 0 := by rw [entry_take M 2 (by omega),h₂]
  exact ⟨(v_upg_eq (consistent ht.1 ht.2) hx (upg_e12 hu').1 hz hu'
    (vOpt_ot hg hx) (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)).trans
    (read_prefix hs hv (by omega) hb hl.le (.inr hu')),target_open hs hb hu⟩

theorem Route.target (hs : standard M) (hv : Prior M) (g : Route M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t)
    (hc : Candidate M y b (entry M 0 (x+1) + (entry M 0 j - entry M 0 d))) :
    (valuation (M.take (d+t+1))).v x = (valuation M).v b ∧
    topped (M.take (j+t)) b ≠ true := by
  induction g generalizing x y b with
  | @base d j t gap =>
    obtain ⟨h₁,h₂,⟨m,hp,hq,he⟩,ha,hb,hn⟩ := hc
    obtain ⟨a,hab,hax,hua⟩ := Split.trace hs gap hx hy h₁ h₂ hp hq he ha hb hn
    refine ⟨Split.jump_value hs hv gap hx hab hax hua,?_⟩
    have ho := target_open hs hax hua
    rw [hx] at ho
    by_cases hda : d ≤ a
    · have ht := gap.top hda (by omega)
      rw [hab] at ht
      rwa [ht]
    rw [shk,if_neg hda] at hab
    subst b
    exact still_open hs (by have := gap.before;omega) (by omega) ho
  | @direct d j t f gap =>
    have hop : Hop M d j t := ⟨f,gap.pos,gap.size.le,gap.same⟩
    have := gap.size
    have := gap.before
    have := gap.pos
    have deep := f.deep_left gap.before gap.same (x+1) (by omega) (by omega)
    obtain ⟨a,hab,ha⟩ := hop.pull hs hx hy deep hc
    obtain ⟨val,op⟩ := ha.realize hs hv (by omega)
    rw [hx] at val op
    obtain ⟨eq,hn⟩ := hop.carry hs hv hab (by have := ha.earlier;omega) op
    exact ⟨val.trans eq,hn⟩
  | @more d j t s k u old gap next pos len size same ih =>
    have hop : Hop M (j+s) k u := ⟨next,pos,size,same⟩
    have hdep := anc0_e0_lt next.path hop.before.ne
    have off := (old.offset hs).1
    have base := (gap.same s (by omega)).1
    have hd := next.deep_left hop.before same (j+s+u) (by omega) le_rfl
    let D := entry M 0 (x+1) + (entry M 0 j - entry M 0 d)
    have endDepth : entry M 0 (j+s+u) ≤ D := by
      unfold D
      rw [Nat.add_assoc]
      rcases lt_or_eq_of_le len with h|h
      · have := (gap.same (s+u) h).1
        rw [hx,Nat.add_assoc]
        omega
      have drop := gap.drop
      rw [entry_col M (j+t)] at drop
      simp only [TRIO.collt] at drop
      rw [hx,Nat.add_assoc,h]
      omega
    rw [show entry M 0 (x+1) + (entry M 0 k - entry M 0 (d+s)) =
      D + (entry M 0 k - entry M 0 (j+s)) by unfold D;omega] at hc
    let z := j+s+u-1
    have hz : z+1 = j+s+u := by unfold z;omega
    obtain ⟨a,hab,hc'⟩ := hop.pull hs hz hy (hd.trans_le endDepth) hc
    have mid : (valuation (M.take (d+s+u+1))).v x = (valuation M).v a ∧
        topped (M.take (j+s+u)) a ≠ true := by
      rcases lt_or_eq_of_le len with h|h
      · have hd' : D = entry M 0 (z+1) := by
          have := (gap.same (s+u) h).1
          unfold D
          rw [hx,hz,Nat.add_assoc,Nat.add_assoc j]
          omega
        rw [hd'] at hc'
        have := gap.size
        obtain ⟨val,op⟩ := hc'.realize hs hv (by omega)
        rw [hz] at val op
        have sameV := (old.synced hs hv (s+u+1) (by omega) (s+u-1) (by omega)).2
        rw [show d+(s+u-1) = x by omega,show j+(s+u-1) = z by omega,
          ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc] at sameV
        exact ⟨sameV.trans val,op⟩
      rw [Nat.add_assoc d,Nat.add_assoc j,h]
      exact ih (by omega : x+1 = d+t) (by omega : z+1 = j+t) hc'
    obtain ⟨val,op⟩ := hop.carry hs hv hab (by have := hc'.earlier;omega) mid.2
    exact ⟨mid.1.trans val,op⟩

#print axioms Route.target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
