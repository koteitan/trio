import Inverse.VaultReturnReplay

/-! # All but the last summand persist under arbitrary prefix extension -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L R : List T} {w : T}

theorem kept_rows (hs : standard M) (hv : Prior M) (hu : u ≤ M.length)
    (len : r < (kids (M.take u) i).length) :
    (kids M i).take r = (kids (M.take u) i).take r := by
  unfold Divergence.kids at *
  rw [List.length_map] at len
  let A := (CL (M.take u) i).take r
  have eq : CL (M.take u) i = A ++ (CL (M.take u) i).drop r := (List.take_append_drop _ _).symm
  have size : A.length = r := by simp [A,len.le]
  cases he : (CL (M.take u) i).drop r with
  | nil =>
    have l := congrArg List.length he
    rw [List.length_drop,List.length_nil] at l
    omega
  | cons c R =>
    rw [he] at eq
    obtain ⟨S,hS,values,_⟩ := extend hs hv hu eq
    rw [hS,← List.map_take,← List.map_take,← size,List.take_left,size]
    exact values

theorem prior_part (hv : Prior M) (n : Nat) : Prior (M.take n) := by
  intro b hb
  rw [List.length_take] at hb
  rw [List.take_take,min_eq_left (by omega)]
  exact hv _ (by omega)

theorem kept_short (hs : standard M) (hv : Prior M) (hu : u ≤ t) (hl : t ≤ M.length)
    (len : r < (kids (M.take u) i).length) :
    (kids (M.take t) i).take r = (kids (M.take u) i).take r := by
  have eq : (M.take t).take u = M.take u := by rw [List.take_take,min_eq_left hu]
  rw [← eq] at len ⊢
  exact kept_rows (Sibling.take hs) (prior_part hv t) (by rw [List.length_take];omega) len

theorem prefix_slot {α : Type} {A B C D : List α} {x y : α}
    (e : A ++ x::B = C ++ y::D) (len : A.length = C.length) :
    A = C ∧ x = y := by
  have he := congrArg (List.take A.length) e
  rw [List.take_left,len,List.take_left] at he
  subst C
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left e)).1⟩

theorem take_slot (hu : P.length < r) :
    (P ++ w::R).take r = P ++ w::R.take (r-P.length-1) := by
  rw [List.take_append,List.take_of_length_le hu.le]
  cases h : r-P.length with
  | zero => omega
  | succ n => simp


#print axioms kept_short
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
