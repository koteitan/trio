import Inverse.VaultReturnSplit

/-! # Transport inside the common window

Both insertion between siblings and a depth translation at a return
act by the same index map on the common columns and their children.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem initial_lift (f : First M d j) (hi : entry M 2 d = 0)
    (hj : entry M 2 j = 0) (g : ReturnGap M d j t) :
    Lift (M.take (j+t)) (M.take (d+t)) j d t := by
  have hdj := g.before
  have ht := g.pos
  have hl := g.size
  have h := deep_left f hdj g.same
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

namespace Split
variable (g : Split M d j t)
include g

theorem kids (hd : d ≤ x) (hl : x < d+t) :
    children (M.take (j+t)) (shk d (j-d) x) =
      (children (M.take (d+t)) x).map (shk d (j-d)) := by
  rcases g.origin with ⟨i,hd',hj,h⟩|⟨f,hi,hj,h⟩
  · exact (h.insert hd' hj g.pos).kids hd
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  have := g.before
  obtain ⟨L,_,hr,hl⟩ := (initial_lift f hi hj h).kids (a:=a) (by omega)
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
  rcases g.origin with ⟨i,hd',hj,h⟩|⟨f,hi,hj,h⟩
  · exact (h.insert hd' hj g.pos).counted hd (by rw [List.length_take];omega) hc
  have ⟨hxc,hc'⟩ := mem_children hc
  rw [List.length_take] at hc'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
  rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos hd];omega,
    show shk d (j-d) (d+b) = j+b by rw [shk,if_pos (by omega)];omega]
  exact (initial_lift f hi hj h).contributes (by omega) (by omega) (by omega)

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

omit g in
theorem restrict_first {k : Nat} (f : First M i k) (hik : i < k) (hs : 0 < s) :
    First (M.take (k+s)) i k := by
  have keep {x y} (hy : y ≤ k) (h : Anc0 M x y) : Anc0 (M.take (k+s)) x y :=
    (anc0_congr_le (B:=k) (fun _ h => par_take M 0 _ (by omega : _ < k+s)) hy).mpr h
  show First (M.take (k+s)) i k
  ·
    refine ⟨keep le_rfl f.path,?_,?_,?_⟩
    · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact f.low
    · intro a hia hak hai hne
      have := hak.le
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact f.high a (anc0_of_take hia) (anc0_of_take hak) hai hne
    obtain ⟨d,hd,hne,hdp⟩ := f.middle
    exact ⟨d,keep (par_lt _ _ _ _ hdp).le hd,hne,by rw [par_take M 0 _ (by omega),hdp]⟩

theorem weak (hs : standard M) (hst : s < t) :
    par (M.take (j+t)) 1 (j+s) =
      (par (M.take (d+t)) 1 (d+s)).map (shk d (j-d)) := by
  have := g.size
  have := g.before
  rcases g.origin with ⟨i,hd,hj,h⟩|⟨f,hi,hj,h⟩
  · have hp := (h.insert hd hj g.pos).weak
      (by rw [List.length_take];omega : d+s < (M.take (d+t)).length)
    rwa [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hp
  have tr := initial_lift f hi hj h
  have ft := restrict_first f g.before g.pos
  have top : (M.take (j+t)).take (d+t) = M.take (d+t) := by rw [List.take_take,min_eq_left (by omega)]
  have tr' : Lift (M.take (j+t)) ((M.take (j+t)).take (d+t)) j d t := by rwa [top]
  have outer (x) (hx : x < d) := external_parents tr' ft g.before (Sibling.take hs) hst hx
  simp only [top] at outer
  cases hp : par (M.take (d+t)) 1 (d+s) with
  | some b =>
    rw [Option.map_some]
    by_cases hl : b < d
    · rw [shk,if_neg (by omega)]
      exact (outer b hl).mpr hp
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    rw [show shk d (j-d) (d+a) = j+a by rw [shk,if_pos (by omega)];omega]
    exact tr.flip.weak hst hp
  | none =>
    cases hq : par (M.take (j+t)) 1 (j+s) with
    | none => rfl
    | some b =>
      suffices ∃ c, par (M.take (d+t)) 1 (d+s) = some c by simp [hp] at this
      by_cases hl : b < j
      · exact ⟨_,(outer b (ft.weak (tr.left.tree s hst) hq hl)).mp hq⟩
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
      exact ⟨_,tr.weak hst hq⟩

theorem parents (hs : standard M) (hv : Prior M) (hst : s < t) :
    vOpt (valuation M) (par M 1 (j+s)) =
      vOpt (valuation (M.take (d+t+1))) (par (M.take (d+t+1)) 1 (d+s)) := by
  have hl := g.size
  have hdj := g.before
  rw [read_opt hs hv (by omega) (by omega),← read_opt hs hv hl.le (by omega : j+s < j+t),
    ← read_opt hs hv (by omega : d+t ≤ M.length) (by omega : d+s < d+t)]
  rw [g.weak hs hst]
  cases he : par (M.take (d+t)) 1 (d+s) with
  | none => rfl
  | some b =>
    have hb := par_lt _ _ _ _ he
    change (valuation (M.take (j+t))).v (shk d (j-d) b) = (valuation (M.take (d+t))).v b
    by_cases hdb : d ≤ b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hdb
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos (by omega)];omega]
      exact (g.sync t le_rfl r (by omega)).2.symm
    have hh := g.weak hs hst
    rw [he,Option.map_some,shk,if_neg hdb] at hh
    rw [shk,if_neg hdb]
    exact (read_prefix hs hv (by omega) (by omega) hl.le (.inl hh)).trans
      (read_prefix hs hv (by omega) hb (by omega) (.inl he)).symm


end Split
#print axioms Split.cl
#print axioms Split.parents
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
