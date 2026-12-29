import Inverse.VaultReturnOpeningLeaf

/-! # Subscripts of all guarded columns in a matched block -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Heart.index (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (f : Heart M i (i+d) r)
    (hr : rk false (i+d) < rk true n) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) (ht : 1 < t)
    (hu : u < t) (guard : TRIO.le1 M i (i+u)) :
    (valuation (M.take (i+d+t))).v (i+d+u) =
      shf ((valuation M).v i) ((valuation M).v (i+d)) ((valuation (M.take (i+t))).v (i+u)) := by
  have frame := f.frame hs pos match' hl (by omega)
  have := f.before
  have good := (hv _ (by omega : i+t < M.length)).1.1
  obtain ⟨left,right⟩ := f.fixed_roots hs hv pos match' hl ht
  rw [← left,← right,show i+d+u = i+u+d by omega]
  refine (frame.map_value good ?_ (by rw [right];exact h.sub _ f.guard.2.1 hr)
    (by rw [left,right];exact strict_guard h f.guard f.before.ne' hr)
    (f.guarded_children hs match' hl) false (by omega : i ≤ i+u)
    (by rw [List.length_take];omega)).1 (by rw [take_guard (by omega) (by omega)];exact guard)
  intro x m hx hl' he hm
  rw [List.length_take] at hl'
  rw [read_prefix hs hv (by omega : x < i+t) (by omega : m < x) (by omega) he]
  apply read_prefix hs hv (by omega : x < i+d+t) (by omega : m < x) hl
  rcases he with e|e
  · left
    rwa [par_take M 1 _ (by omega),← par_take M 1 _ (by omega : x < i+t)]
  obtain ⟨lt,eq⟩ := upg_of_take e
  rw [upg_take M (by omega)]
  exact .inr eq



variable {V U W X : T}

theorem join_shf (hv : isOT V = true) (hu : isOT U = true) (le : V ≤ U)
    (hx : isOT X = true) : shf U W (shf V U X) = shf V W X := by
  have eq : Ytosk.sub U U = z := by
    have he := shf_self (V:=U) (V':=z)
    simp only [shf,add_z_left,sh_eq_z_iff] at he
    exact he
  simp only [shf,sub_add_dist _ hu hu le_rfl,eq,add_z_left,join_sh hv hu le (isOT_sub_sfx hx V)]

theorem same_shf (hv : isOT V = true) (hx : isOT X = true) (le : V ≤ X) :
    shf V V X = X := by
  rw [shf,same_sh hv (isOT_sub_sfx hx V),add_sub_cancel' hv hx le]


#print axioms Heart.index
#print axioms join_shf
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
