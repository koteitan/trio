import Inverse.VaultReturnChain

/-! # Geometry of iterated returns

The last immediate return lies above the left endpoint of the
previous gap, even when the two differences occur at the same offset.
This ensures that a translation acts on all descendants of the new root.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem ReturnGap.pull_path (g : ReturnGap M d j t) (off : entry M 0 d ≤ entry M 0 j)
    (hst : s < t)
    (hr : Anc0 M (j+s) (j+t)) : Anc0 M (d+s) (d+t) := by
  have h₀ := (g.same s hst).1
  apply path_of_depth (by omega)
  intro a ha ha'
  rcases lt_or_eq_of_le ha' with hlt|heq
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ a by omega)
    have := (g.same r (by omega)).1
    have := anc0_interval hr (j+r) (by omega) (by omega)
    omega
  subst a
  have := anc0_e0_lt hr (by omega)
  have ht := g.drop
  rw [entry_col M (j+t)] at ht
  simp only [TRIO.collt] at ht
  omega


theorem Route.branch (hs : standard M) (p : Route M d j t) :
    Cut.Split M d j t ∨
    (entry M 2 d = 0 ∧ entry M 2 j = 0 ∧ Anc0 M d (d+t)) := by
  induction p with
  | base gap => exact .inl gap
  | direct f gap =>
    exact .inr ⟨f.zero,f.bottom,path_of_depth (by omega) (f.deep_left gap.before gap.same)⟩
  | @more d j t s k u old gap next pos len size same _ =>
    have hi := (mem_children next.child).1
    have deep := next.deep_left hi same
    refine .inr ⟨(gap.same s (by omega)).2.2.trans next.zero,next.bottom,?_⟩
    have path : Anc0 M (j+s) (j+s+u) := path_of_depth (by omega) deep
    rcases lt_or_eq_of_le len with h|h
    · apply path_of_depth (by omega)
      intro z hz hz'
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ z)
      have := (gap.same s (by omega)).1
      have := (gap.same a (by omega)).1
      have := deep (j+a) (by omega) (by omega)
      omega
    rw [Nat.add_assoc,h] at path ⊢
    exact gap.pull_path (old.offset hs).1 (by omega) path

namespace Chain
variable (g : Chain M d j t)
include g

theorem offset (hs : standard M) : entry M 0 d ≤ entry M 0 j := (g.route.offset hs).1

theorem left_path (hs : standard M) (hst : s < t) (hr : Anc0 M (j+s) (j+t)) :
    Anc0 M (d+s) (d+t) := g.toReturnGap.pull_path (g.offset hs) hst hr

theorem branch : Cut.Split M d j t ∨
    (entry M 2 d = 0 ∧ entry M 2 j = 0 ∧ Anc0 M d (d+t) ∧
    Lift (M.take (j+t)) (M.take (d+t)) j d t) := by
  rcases g.route.branch g.std with gap|⟨hi,hj,path⟩
  · exact .inl gap
  refine .inr ⟨hi,hj,path,?_⟩
  have hdj := g.before
  have ht := g.pos
  have hl := g.size
  have h := anc0_interval path
  refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hj],?_⟩,
    ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,?_,?_,?_⟩
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx.le
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    have := (g.same u (by omega)).1
    have := h (d+u) (by omega) (by omega)
    omega
  · intro a ha
    apply path_of_depth (by omega)
    intro x hx hx'
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact h x hx (by omega)
  · intro a ha
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact (g.same a ha).1.symm
  · intro a ha
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
    exact (g.same a ha).2.1.symm
  · intro a ha
    rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact (g.same a ha).2.2.symm

theorem kids (hd : d ≤ x) (hl : x < d+t) :
    children (M.take (j+t)) (shk d (j-d) x) =
      (children (M.take (d+t)) x).map (shk d (j-d)) := by
  rcases g.branch with gap|⟨_,_,_,tr⟩
  · exact gap.kids hd hl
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
  rcases g.branch with gap|⟨_,_,_,tr⟩
  · exact gap.counted hd hl hc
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


#print axioms cl
end Chain
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
