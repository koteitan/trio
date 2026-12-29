import Inverse.VaultReturnGrandStep

/-! # Internal steps along the preceding column path -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.inactive_step (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (hn : ¬ Anc0 M (j+s) (j+t))
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [c])
    (step : rk true (shk d (j-d) c) < rk true (j+s) →
      (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c) :
    (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s) := by
  by_contra! rev
  have tie := ctx.tie_or_bad H hv h hh rev
  have eq := tie.rows.resolve_right (fun need => hn (ctx.need_path H hv h hh need))
  obtain ⟨L,R,left,right,_⟩ := Chain.align_kids H.std hv ctx.window ctx.within he
  rw [Divergence.kids,Divergence.kids,left,right,List.map_append,List.map_cons] at eq
  have ec := (at_place eq.symm (by simp)).1
  exact (step (ctx.slot hv h he).2).ne ec

theorem left_jump (hs : standard M) (hv : Prior M) (ht : t < M.length) (hi : i+1 < t)
    (hu : upg M i = some k) :
    (valuation (M.take t)).v i = (valuation (M.take t)).v k := by
  have ht' := Sibling.take (i:=t) hs
  have hg := (hv _ ht).1.1
  have hi' : i < (M.take t).length := by rw [List.length_take];omega
  have h₁ := (upg_e12 hu).1
  have h₂ : entry M 2 i = 0 := by
    have := (sInvXJ_std hs.1 hs.2).1.z2 i
    have := (upg_e12 hu).2
    omega
  refine v_upg_eq (consistent ht'.1 ht'.2) hi' (by rwa [entry_take M 1 (by omega)])
    (by rwa [entry_take M 2 (by omega)]) (by rwa [upg_take M hi]) (vOpt_ot hg hi') ?_
  exact fun _ _ _ _ hk => hg.ot_o _ (mem_children hk).2

theorem Fence.jump_step (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : Fence M d j t s r) (hx : s ≤ u) (hu : u+1 < t) (hb : s ≤ b)
    (hl : rk false (j+u) < rk true n) (e : upg M (d+u) = some (d+b))
    (step : rk false (j+b) < rk false (j+u) →
      (valuation M).v (j+b) < (valuation (M.take (d+t+1))).v (d+b)) :
    (valuation M).v (j+u) < (valuation (M.take (d+t+1))).v (d+u) := by
  have g := f.window
  have := g.size
  have := g.before
  have hr := f.transport hx hu hb e
  have h₁ := (upg_e12 hr).1
  have h₂ : entry M 2 (j+u) = 0 := by
    have := (sInvXJ_std g.std.1 g.std.2).1.z2 (j+u)
    have := (upg_e12 hr).2
    omega
  have hm : j+u < M.length := by omega
  rw [upgraded h hm hl h₁ h₂ hr,left_jump g.std hv (by omega : d+t+1 < M.length) (by omega) e]
  exact step (((h.rank _ hm).2.2 h₁).2.1 h₂ _ hr)

#print axioms Stage.inactive_step
#print axioms Fence.jump_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
