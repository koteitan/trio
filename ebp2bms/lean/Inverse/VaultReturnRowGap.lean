import Inverse.VaultReturnRowCut

/-! # A row of grandchildren across a first difference

For a difference strictly below a common child we use a strict
comparison of that child's output. For a new left child only the
middle row on the new right tail has to be checked.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def Sharp (M : Mat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {d j t s}, Chain M d j t → s < t → rk true (j+s) < r →
    entry M 2 (j+s) = 0 → Anc0 M (d+s) (d+t) →
    (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s)

namespace RowCut
open BumpAt

theorem new_low (hs : standard M) (g : Chain M d j t) (hst : s < t)
    (ha : d+t ∈ children M (d+s)) (hz : entry M 2 (d+t) = 0)
    (hk : k ∈ children M (j+s)) (hle : j+t ≤ k) : entry M 1 k < entry M 1 (d+t) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hr := anc_between (anc0_of_child hk) (j+t) (by omega) hle
  have := g.before
  have := g.size
  have := g.offset hs
  have h₀ := (g.same s hst).1
  have := X.r0p _ _ (mem_children_iff.mp ha).2
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  have := anc0_e0_lt hr (by omega)
  have hu : j+t ∈ children M (j+s) := by
    obtain ⟨b,hb,hb'⟩ := child_toward hr (by omega) (by omega)
    have := X.r0p _ _ (mem_children_iff.mp hb).2
    by_cases e : b = j+t
    · rwa [← e]
    have := anc0_e0_lt hb' e
    omega
  exact (child_mid hs hu hk hle).trans_lt (by omega)

theorem at_end (hs : standard M) (g : Chain M d j t) (hst : s < t)
    (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (v : BumpAt M p n rk y)
    (hc : Under M y (j+s)) (sharp : Sharp M rk (rk false y))
    (f : Nat → T)
    (val : ∀ a ∈ children (M.take (d+t+1)) (d+s), Single (f a) ∧
      (valuation (M.take (d+t+1))).o a ≤ f a)
    (low : d+t ∈ children M (d+s) →
      entry M 2 (d+t) = 0 ∧ ∀ k ∈ children M (j+s), entry M 1 k < entry M 1 (d+t) →
        (valuation M).o k < f (d+t)) :
    sumN (rowAt M (j+s)) ≤ sumN ((children (M.take (d+t+1)) (d+s)).map f) ∧
    (Anc0 M (d+s) (d+t) →
      sumN (rowAt M (j+s)) < sumN ((children (M.take (d+t+1)) (d+s)).map f)) := by
  have := g.size
  have := g.before
  let A := children (M.take (d+t)) (d+s)
  let w := (valuation M).o ∘ shk d (j-d)
  obtain ⟨_,R,_,right,_,late⟩ := split_kids g hst
  obtain ⟨L,left,_⟩ := kids (M.take (d+t+1)) (d+s) (d+t)
  rw [List.take_take,min_eq_left (by omega)] at left
  have eL : (children (M.take (d+t+1)) (d+s)).map f = A.map f ++ L.map f := by
    rw [left,List.map_append]
  have eR : rowAt M (j+s) = A.map w ++ R.map (valuation M).o := by
    rw [rowAt,right,List.map_append,List.map_map]
  have hL : ∀ x ∈ (children (M.take (d+t+1)) (d+s)).map f, Single x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (val _ ha).1
  have hR := v.row H hv h hh hc
  rw [eL] at hL ⊢
  rw [eR] at hR ⊢
  have cmp (a) (ha : a ∈ A) :
      w a ≤ f a ∧ (Anc0 M a (d+t) → w a < f a) := by
    obtain ⟨hl,hl'⟩ := mem_children ha
    unfold A at ha
    rw [List.length_take] at hl'
    rw [children_take,List.mem_filter] at ha
    have hm := (g.inserted (by omega : d ≤ d+s) ha.1 (by omega)).1
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
    unfold w
    simp only [Function.comp_apply,shk,if_pos (by omega : d ≤ d+s),if_pos (by omega : d ≤ d+u),
      show d+s+(j-d) = j+s by omega,show d+u+(j-d) = j+u by omega] at hm ⊢
    have rank := v.rank h hc hm
    have vf := (val (d+u) (by rw [children_take,List.mem_filter];exact ⟨ha.1,decide_eq_true (by omega)⟩)).2
    exact ⟨le_trans (v.lower g true u (by omega) rank) vf,fun path =>
      (sharp g (by omega : u < t) rank (grand_zero hs hc.1 hc.2 hm) path).trans_le vf⟩
  have le (a) (ha : a ∈ A) := (cmp a ha).1
  have strict (path : Anc0 M (d+s) (d+t)) :
      sumN (A.map w ++ R.map (valuation M).o) < sumN (A.map f ++ L.map f) := by
    obtain ⟨a,ha,ha'⟩ := child_toward path (by omega) (by omega)
    rcases lt_or_eq_of_le ha'.le with lt|eq
    · by_contra! rev
      have haA : a ∈ A := by
        unfold A
        rw [children_take,List.mem_filter]
        exact ⟨ha,decide_eq_true lt⟩
      exact (cmp _ haA).2 ha' |>.ne (agree hL hR le rev _ haA)
    subst a
    obtain ⟨hz,low⟩ := low ha
    have hsn : children (M.take (d+t+1)) (d+s) = A ++ [d+t] := by
      have hem := children_split_x (M:=M.take (d+t+1))
        (by rw [List.length_take];omega : d+t+1 = (M.take (d+t+1)).length)
        (show d+t ∈ children (M.take (d+t+1)) (d+s) by
          rw [children_take,List.mem_filter];exact ⟨ha,decide_eq_true (by omega)⟩)
      rw [← children_take,List.take_take,min_eq_left (by omega)] at hem
      exact hem
    have he : L = [d+t] := List.append_cancel_left (left.symm.trans hsn)
    rw [he,List.map_singleton] at hL ⊢
    apply extra hL hR le
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have hm : k ∈ children M (j+s) := by rw [right];exact List.mem_append_right _ hk
    exact low _ hm (new_low hs g hst ha hz hm (late _ hk))
  refine ⟨?_,strict⟩
  by_cases path : Anc0 M (d+s) (d+t)
  · exact (strict path).le
  have hem : R = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have hm : k ∈ children M (j+s) := by rw [right];exact List.mem_append_right _ hk
    exact path (g.left_path hs hst (anc_between (anc0_of_child hm) _ (by omega) (late _ hk)))
  rw [hem,List.map_nil,List.append_nil] at hR ⊢
  exact extend hL hR le

theorem at_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s false) (v : BumpAt M p n rk (j+s))
    (sharp : Sharp M rk (rk false (j+s)))
    (hu : u < t) (hb : Under M (d+s) (d+u)) (hc : Under M (j+s) (j+u)) :
    sumN (rowAt M (j+u)) ≤ sumN (rowAt (M.take (d+t+1)) (d+u)) ∧
    (Anc0 M (d+u) (d+t) →
      sumN (rowAt M (j+u)) < sumN (rowAt (M.take (d+t+1)) (d+u))) := by
  have := ctx.window.before
  have := ctx.window.size
  apply at_end H.std ctx.window hu H hv h hh v hc sharp (valuation (M.take (d+t+1))).o
  · intro a ha
    have ht := Sibling.take (i:=d+t+1) H.std
    exact ⟨single_o (consistent ht.1 ht.2) (hv _ (by omega : d+t+1 < M.length)).1.1
      (mem_children ha).2,le_rfl⟩
  intro ha
  exact ⟨grand_zero H.std hb.1 hb.2 ha,fun _ hk lt =>
    ctx.lower_grand H hv h hh v.positive v.bottom hb.1 hb.2 ha (by omega) hc.1 hc.2 hk lt⟩

#print axioms at_bump
#print axioms at_end
end RowCut
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
