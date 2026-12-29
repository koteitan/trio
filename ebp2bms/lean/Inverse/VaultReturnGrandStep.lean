import Inverse.VaultReturnWeightCall

/-! # Compare a bump term using a strict grandchild inside the shared prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open BumpAt

theorem Stage.grand_step (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (sharp : Sharp M rk (rk false (j+s)))
    (hu : u < t) (ha : a < t)
    (hb : Under M (d+s) (d+u)) (hk : d+a ∈ children M (d+u))
    (step : rk true (j+a) < rk false (j+s) →
      (valuation M).o (j+a) < (valuation (M.take (d+t+1))).o (d+a)) :
    (valuation M).v (j+s) < (valuation (M.take (d+t+1))).v (d+s) := by
  have g := ctx.window
  have hst := ctx.within
  have := g.size
  have := g.before
  have hs : shk d (j-d) (d+s) = j+s := by rw [shk,if_pos (by omega)];omega
  have eu : shk d (j-d) (d+u) = j+u := by rw [shk,if_pos (by omega)];omega
  have hc : Under M (j+s) (j+u) := by
    rw [← hs,← eu]
    exact ⟨(g.inserted (by omega) hb.1 (by omega)).1,
      (g.raised (by omega) (by omega) (by omega) (by omega)).mpr hb.2⟩
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hz := X.loc.2.2.1 _ _ hc.1 hc.2
  have v : BumpAt M p n rk (j+s) :=
    ⟨fun e => Nat.zero_ne_one ((X.r12 _ e).symm.trans hz),hz,ctx.small,ctx.prior,ctx.lower⟩
  apply ctx.strict_weight_call H hv h hh sharp hb
  right
  refine ⟨by omega,?_⟩
  rw [eu]
  have ht := Sibling.take (i:=d+t+1) H.std
  have hL : ∀ val ∈ rowAt (M.take (d+t+1)) (d+u), Single val := by
    intro val hm
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    exact single_o (consistent ht.1 ht.2) (hv _ (by omega : d+t+1 < M.length)).1.1
      (mem_children hk).2
  have hR := v.row H hv h hh hc
  apply omega_lt_omega (isOT_sumN _ (fun _ ht => (hR.1 _ ht).1))
    (isOT_sumN _ (fun _ ht => (hL _ ht).1))
  let A := children (M.take (d+t)) (d+u)
  let w := (valuation M).o ∘ shk d (j-d)
  let f := (valuation (M.take (d+t+1))).o
  obtain ⟨_,R,_,right,_,_⟩ := RowCut.split_kids g hu
  obtain ⟨L,left,_⟩ := RowCut.kids (M.take (d+t+1)) (d+u) (d+t)
  rw [List.take_take,min_eq_left (by omega)] at left
  have eL : rowAt (M.take (d+t+1)) (d+u) = A.map f ++ L.map f := by
    rw [rowAt,left,List.map_append]
  have eR : rowAt M (j+u) = A.map w ++ R.map (valuation M).o := by
    rw [rowAt,right,List.map_append,List.map_map]
  rw [eL] at hL ⊢
  rw [eR] at hR ⊢
  have rank (i) (hm : i ∈ A) : rk true (shk d (j-d) i) < rk false (j+s) := by
    apply v.rank h hc
    rw [right]
    exact List.mem_append_left _ (List.mem_map_of_mem hm)
  have le (i) (hm : i ∈ A) : w i ≤ f i := by
    obtain ⟨h₁,h₂⟩ := mem_children hm
    rw [List.length_take] at h₂
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ i by omega)
    have hr := rank _ hm
    unfold w
    simp only [Function.comp_apply,shk,if_pos (by omega : d ≤ d+q),
      show d+q+(j-d) = j+q by omega] at hr ⊢
    exact ctx.inside true _ (by omega) hr
  have mem : d+a ∈ A := by
    unfold A
    rw [children_take,List.mem_filter]
    exact ⟨hk,decide_eq_true (by omega)⟩
  by_contra! rev
  have eq := RowCut.agree hL hR le rev _ mem
  have hr := rank _ mem
  unfold w at eq
  simp only [Function.comp_apply,shk,if_pos (by omega : d ≤ d+a),
    show d+a+(j-d) = j+a by omega] at hr eq
  exact (step hr).ne eq

#print axioms Stage.grand_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
