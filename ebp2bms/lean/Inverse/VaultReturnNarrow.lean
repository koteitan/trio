import Inverse.VaultReturnOmegaBound

/-! # Remaining local comparisons for the full inverse

The first difference is past the first grandchild for a weight
and past the first child for an output. Every possible reversal
is on both ancestor paths.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

structure DeepWeight (M : Mat) (d j t s : Nat) : Prop extends WeightCase M d j t s where
  left : Front M (d+s)
  right : Front M (j+s)
  late : s+2 < t
  low : entry M 1 (j+s+2) < entry M 1 (j+s)
  depth : entry M 0 (d+s)+1 < entry M 0 (d+t)
  path : Anc0 M (d+s) (d+t) ∧ Anc0 M (j+s) (j+t)
  witness : ∃ c ∈ children M (j+s), col M c = bump M (j+s) ∧ ∃ k ∈ children M c,
    entry M 1 k = entry M 1 (j+s+2) ∧
    (valuation (M.take (d+t+1))).o (d+s+2) ≤ (valuation M).o k

theorem weight_deep (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s false) (bad : WeightCase M d j t s) :
    DeepWeight M d j t s := by
  obtain ⟨fl,fr,hl⟩ := weight_window H hv h hh ctx bad
  have g := ctx.window
  have := g.size
  obtain ⟨b,hb,_,ha⟩ := new_path H.std bad.new (by omega) g.size
  have hr := (anc0_of_child hb).trans ha
  refine ⟨bad,fl,fr,hl,?_,weight_depth H.std g ctx.within bad.new,
    ⟨g.left_path H.std ctx.within hr,hr⟩,?_⟩
  · by_contra! he
    have X := (sInvXJ_std H.std.1 H.std.2).1
    obtain ⟨_,hleaf,hgc,hch⟩ := X.loc.2.2.2 _ _ _ fr.first fr.bumpCol fr.grand he
    obtain ⟨L,hL⟩ := List.getLast?_eq_some_iff.mp hgc
    obtain ⟨K,hK⟩ := List.getLast?_eq_some_iff.mp hch
    have all {i c x : Nat} {A : List Nat} (e : children M i = A ++ [x]) (hm : c ∈ children M i) :
        c ≤ x := by
      have h := children_sorted M i
      rw [e] at hm h
      rcases List.mem_append.mp hm with h'|h'
      · exact ((List.pairwise_append.mp h).2.2 c h' _ List.mem_cons_self).le
      exact (List.mem_singleton.mp h').le
    obtain ⟨c,hc,_,hc'|⟨k,hk,hk'⟩⟩ := bad.new
    · have := all hK hc;omega
    have := all hK hc
    have := (mem_children hc).1
    rw [show c = j+s+1 by omega] at hk
    have := all hL hk
    omega
  obtain ⟨c,hc,ec,k,hk,hge⟩ := bad.witness H hv h ctx fl hl.le
  have hsub : entry M 1 (d+s+2) ≤ entry M 1 k :=
    le_of_not_gt (fun hlt => hge.not_gt (lower_grand H hv h hh ctx bad.positive bad.bottom
      fl.first fl.bumpCol fl.grand (by omega) hc ec hk hlt))
  have eq := (g.same _ hl).2.1
  rw [← Nat.add_assoc,← Nat.add_assoc] at eq
  exact ⟨c,hc,ec,k,hk,(front_of H.std hc ec hk).2.antisymm (by omega),hge⟩

structure DeepOutput (M : Mat) (d j t s : Nat) : Prop extends OutputCase M d j t s where
  late : s+1 < t
  path : Anc0 M (d+s) (d+t) ∧ Anc0 M (j+s) (j+t)
  direct : d+t ∈ children M (d+s) →
    j+t ∈ children M (j+s) ∧
    entry M 2 (j+s) = 0 ∧ entry M 1 (j+s) < entry M 1 (j+s+1) ∧
    entry M 1 (d+t) = entry M 1 (d+s)+1 ∧
    (entry M 1 (j+s) ≤ entry M 1 (j+t) ∨ upg M (d+t-1) = some (d+t))
  horizontal : Thin M (j+s) → ∀ a ∈ CL (M.take (d+t+1)) (d+s), entry M 2 a = 0

theorem output_deep (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s) :
    DeepOutput M d j t s := by
  have hr := active H hv h hh ctx bad
  refine ⟨bad,output_window H hv h hh ctx bad,
    ⟨ctx.window.left_path H.std ctx.within hr,hr⟩,?_,?_⟩
  · intro ha
    obtain ⟨hu,eb|⟨he,_,hh'⟩⟩ := direct_shape H hv h hh ctx bad ha
    · exact (not_bump H hv h ctx bad ha eb).elim
    obtain ⟨hl,hz⟩ := direct_high H hv h hh ctx bad ha
    exact ⟨hu,hz,hl,he,hh'⟩
  intro lev a ha
  by_contra hn
  have hs := Sibling.take (i:=d+t+1) H.std
  have hr := (mem_children (cl_mem_children ha)).2
  rw [List.length_take] at hr
  have := ctx.within
  have hl := row_two hs ha (by rw [entry_take M 2 (by omega : a < d+t+1)];exact hn)
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at hl
  exact hl.not_ge (lev.excludes H hv h hh ctx bad ha hn)

def NarrowCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, (Trial M p n rk d j t s false → ¬ DeepWeight M d j t s) ∧
    (Trial M p n rk d j t s true → ¬ DeepOutput M d j t s)

theorem complete_of_narrow (cases : NarrowCases) : Complete := by
  apply complete_of_local
  intro M p H hv ht rk n h hh d j t s
  obtain ⟨v,o⟩ := cases M p H hv ht rk n h hh d j t s
  exact ⟨fun ctx bad => v ctx (weight_deep H hv h hh ctx bad),
    fun ctx bad => o ctx (output_deep H hv h hh ctx bad)⟩

#print axioms weight_deep
#print axioms output_deep
#print axioms complete_of_narrow
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
