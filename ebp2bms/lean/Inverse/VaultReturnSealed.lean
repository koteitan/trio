import Inverse.VaultReturnClosedCases

/-! # Compare completed copies using a bound on the final upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Sealed

structure ReturnGap (M : Mat) (d j t : Nat) : Prop where
  before : d < j
  pos : 0 < t
  size : j+t < M.length
  same : Aligned M d j t

structure Chain (M : Mat) (d j t : Nat) : Prop extends ReturnGap M d j t where
  sync : Synced M d j t
  lift : Lift (M.take (j+t)) (M.take (d+t)) j d t
  transfer : StrictTransfer M d j t
  trace : Traceable M d j t
  depth : entry M 0 (j+t) ≤ entry M 0 (d+t) + (entry M 0 j - entry M 0 d)
  anchor_lt : ∀ {y m c}, y+1 = j+t → Anchor M y m c →
    entry M 0 c < entry M 0 (d+t) + (entry M 0 j - entry M 0 d)

theorem Chain.parents (g : Chain M d j t) (hs : standard M) (hv : Prior M) (hst : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) =
      vOpt (valuation (M.take (d+t+1))) (par (M.take (d+t+1)) 1 (d+s)) := by
  have := g.before
  have := g.size
  rw [read_opt hs hv (by omega) (by omega),StrictTransfer.parents hs g.transfer g.same g.before g.size.le hst]


namespace Chain
variable (g : Chain M d j t)
include g
theorem kids (hd : d ≤ x) (hl : x < d+t) :
    children (M.take (j+t)) (shk d (j-d) x) =
      (children (M.take (d+t)) x).map (shk d (j-d)) := by
  have tr := g.lift
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  have := g.before
  obtain ⟨L,_,hr,hl⟩ := tr.kids (a:=a) (by omega)
  rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos hd];omega,hr,hl,List.map_map]
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,shk,if_pos (by omega : d ≤ d+u)]
  omega

theorem counted (hd : d ≤ x) (hl : x < d+t)
    (hc : c ∈ children (M.take (d+t)) x) :
    Counted (M.take (j+t)) (shk d (j-d) x) (shk d (j-d) c) ↔
      Counted (M.take (d+t)) x c := by
  have := g.before
  have := g.size
  have tr := g.lift
  have ⟨hxc,hc'⟩ := mem_children hc
  rw [List.length_take] at hc'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
  rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos hd];omega,
    show shk d (j-d) (d+b) = j+b by rw [shk,if_pos (by omega)];omega]
  exact tr.contributes (by omega) (by omega) (by omega)

theorem cl (hd : d ≤ x) (hl : x < d+t) :
    CL (M.take (j+t)) (shk d (j-d) x) =
      (CL (M.take (d+t)) x).map (shk d (j-d)) := by
  unfold CL
  rw [g.kids hd hl,List.filter_map]
  congr 1
  apply List.filter_congr
  intro c hm
  simp only [Function.comp_apply,g.counted hd hl hm]

theorem raised (hd : d ≤ x) (hl : x < d+t) (hc : d ≤ c) (hc' : c < d+t) :
    col M (shk d (j-d) c) = bump M (shk d (j-d) x) ↔ col M c = bump M x := by
  have := g.before
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos hd];omega,
    show shk d (j-d) (d+b) = j+b by rw [shk,if_pos hc];omega]
  obtain ⟨h₀,h₁,h₂⟩ := g.same a (by omega)
  obtain ⟨e₀,e₁,e₂⟩ := g.same b (by omega)
  rw [col_eq_entries,col_eq_entries,bump,bump,e₁,e₂,h₁]
  simp only [Prod.mk.injEq]
  exact and_congr (by omega) Iff.rfl



end Chain

namespace Chain
theorem at_jump (H : Data M p) (_hv : Prior M) (h : Ready M (valuation M) rk n)
    (g : Chain M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t) (hr : rk false y < rk true n)
    (prev : Before M p rk (rk false y)) (hu : upg M y = some b) :
    (valuation M).v y ≤ (valuation (M.take (d+t+1))).v x := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hl := g.size
  have lt := g.depth
  rw [← hy,← hx] at lt
  have := g.pos
  have := g.before
  have h₁ := (upg_e12 hu).1
  have h₂ : entry M 2 y = 0 := by have := X.z2 y;have := (upg_e12 hu).2;omega
  have hyl : y < M.length := by omega
  rw [upgraded h hyl hr h₁ h₂ hu]
  obtain ⟨m,hp,hq,he,heq|⟨ha,hb⟩⟩ := upg_spec hu
  · subst b
    obtain ⟨r,c,hc⟩ := anchor X hu
    have e := hc.eq.symm.trans hc.shape
    have hr₁ := e1_of_col e
    have hr₂ := e2_of_col e
    have hr' := par1_entry_lt hc.par
    have hc' := hc.earlier
    have := X.z2 (y+1)
    have nn : Neighbors M r c (y+1) :=
      ⟨hc.left,hc.right,by omega,hc.next,hc.eq,by omega,by omega⟩
    have hnext := g.anchor_lt hy hc
    rw [← hx] at hnext
    obtain ⟨val,op⟩ := g.trace hx hy
      (show Candidate M y c _ from ⟨h₁,h₂,⟨_,hc.par,hc.same,hc.shape⟩,hc.above,hc.earlier,hnext⟩)
    have small := ((h.rank y hyl).2.2 h₁).2.1 h₂ _ hu
    have := H.len
    rw [val]
    exact (prev nn small).trans_eq (fixed_step H (by omega) (by omega) op).symm
  have he₀ := upg_climb_e0 hu (by omega)
  exact (g.trace hx hy
    (show Candidate M y b _ from ⟨h₁,h₂,⟨_,hp,hq,he⟩,ha,hb,by omega⟩)).1.symm.le


theorem forward_left (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hs' : s+1 < t) (hu : upg M (j+s) = some (j+s+1)) :
    (valuation (M.take (d+t+1))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s+1) := by
  have tr := g.lift
  have hdj := g.before
  have hl := g.size
  have hh := tr.upgrade (a:=s) (b:=s+1) (by omega)
    (by rw [upg_take M (by omega : j+s+1 < j+t)];exact hu)
  rw [upg_take M (by omega : d+s+1 < d+t)] at hh
  have ht : upg (M.take (d+t+1)) (d+s) = some (d+s+1) := by
    rw [upg_take M (by omega : d+s+1 < d+t+1)]
    exact hh
  have hts := Sibling.take (i:=d+t+1) hs
  have hg := (hv (d+t+1) (by omega)).1.1
  have hlt : d+s < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have hz : entry (M.take (d+t+1)) 2 (d+s) = 0 := by
    have := (sInvXJ_std hts.1 hts.2).1.z2 (d+s)
    have := (upg_e12 ht).2
    omega
  exact v_upg_eq (consistent hts.1 hts.2) hlt (upg_e12 ht).1 hz ht (vOpt_ot hg hlt)
    (fun _ _ _ _ hm => hg.ot_o _ (mem_children hm).2)


end Chain
end Sealed


#print axioms Sealed.Chain.at_jump
#print axioms Sealed.Chain.parents
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
