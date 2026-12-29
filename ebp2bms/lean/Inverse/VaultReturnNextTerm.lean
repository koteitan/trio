import Inverse.VaultReturnFirstAfter

/-! # Cancel matching terms up to the last old counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {A B D F L P R S : List T} {e w W Z : T}

theorem next_term (len : A.length = B.length) (le : A.length ≤ P.length)
    (left : A ++ e::Z::L = (P ++ [w]) ++ D)
    (src : B ++ e::R = P ++ W::F) (lt : W < w)
    (loss : ¬ Outrun (P ++ [w]) (P.take A.length ++ e::S)) :
    Z ∈ P ++ [w] ∧ ∃ y T', S = y::T' ∧ Z ≤ y := by
  have strict : A.length < P.length := by
    apply lt_of_le_of_ne le
    intro h
    rw [List.append_assoc,List.singleton_append] at left
    have := (prefix_slot left h).2
    exact lt.ne (((prefix_slot src (len.symm.trans h)).2.symm).trans this)
  have he := List.take_append_drop A.length (P ++ [w])
  rw [List.take_append_of_le_length le] at he
  have large : 2 ≤ ((P ++ [w]).drop A.length).length := by
    simp only [List.length_drop,List.length_append,List.length_singleton];omega
  obtain ⟨j,l,K,eq⟩ : ∃ j l K, (P ++ [w]).drop A.length = j::l::K := by
    revert large
    cases (P ++ [w]).drop A.length with
    | nil => simp
    | cons j J =>
      cases J with
      | nil => simp
      | cons l K => exact fun _ => ⟨_,_,_,rfl⟩
  rw [eq] at he
  rw [← he,List.append_assoc,List.cons_append,List.cons_append] at left
  have pe := prefix_slot left (by simp [Nat.min_eq_left le])
  rw [pe.1,List.length_take,Nat.min_eq_left le] at left
  obtain ⟨rfl,tail⟩ := List.cons.inj (List.append_cancel_left left)
  obtain ⟨rfl,_⟩ := List.cons.inj tail
  rw [← he] at loss
  have no := Outrun.cancel loss
  refine ⟨by rw [← he];simp,?_⟩
  cases S with
  | nil => exact (no (.inl ⟨_,_,rfl⟩)).elim
  | cons y S => exact ⟨y,S,rfl,head_le (fun h => no (h.cons _))⟩


variable {E : T} {z' : Nat}
set_option maxHeartbeats 800000 in
theorem OldSlot.next_large (H : Data M p) (hv : Prior M)
    (last : LastRise M rk y (kids (M.take b) x) i k a L P w)
    (v : FinalReplay M x y b i a r u P)
    (gap : HeartGap M x a (r+1) u) (slot : OldSlot M x b i k a u m E)

    (hl : b < M.length) (opening : Opened M x (x+z') (x+u))
    (same : (valuation M).o (i+m) = (valuation M).o (a+m)) :
    ∃ j T', CL M a = CL (M.take (a+u)) a ++ j::T' ∧
      LargeAt ((valuation M).v a) ((valuation M).o j) ∧
      (valuation (M.take b)).o (x+z') ≤ (valuation M).o j := by
  have := v.len
  have := v.long
  have := gap.size
  have := last.heart.before
  obtain ⟨D,ed⟩ := slot.source
  obtain ⟨C,ec⟩ := slot.right
  obtain ⟨S,es,_,_⟩ := extend H.std hv (by omega : i+u ≤ M.length) ed
  obtain ⟨T',et,_,_⟩ := extend H.std hv gap.size.le ec
  have len := congrArg List.length (v.prior u (by omega) le_rfl)
  have len' := congrArg List.length (v.finish.rows u (by omega) le_rfl)
  simp only [Divergence.kids,ed,ec,List.length_map,List.length_append,List.length_singleton] at len len'
  have count : D.length = C.length := by omega
  have bound := v.bound
  rw [Divergence.kids,List.length_map] at bound
  have le : C.length ≤ P.length := by omega
  have fro := v.finish.frozen H.std hv (by omega : 0 < u) le_rfl v.len.le hl.le
    (by rw [Divergence.kids,List.length_map];omega : C.length < (kids (M.take (x+u)) x).length)
  obtain ⟨Q,full⟩ := (last.path.move last.toVisit).sublist
  have fix := congrArg (List.take C.length) v.fixed
  rw [← List.map_take] at fix
  rw [full,List.append_assoc,List.take_append_of_le_length le,fix,Divergence.kids,et,
    ← List.map_take,List.take_left] at fro

  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨J,ej⟩ := opening.cut H.std hv v.len hl.le
  rw [ea,List.append_assoc,List.singleton_append] at ej
  rw [ea,List.length_append,List.length_singleton] at len'
  have lc : (A.map (valuation (M.take b)).o).length = (D.map (valuation M).o).length := by
    simp only [List.length_map];omega
  have one := slot.sub.antisymm (slot.high.trans_eq same.symm)
  have two := slot.high.antisymm (same.ge.trans slot.sub)
  obtain ⟨W,R,drop,lt,_⟩ := last.drop
  have lost := last.lost
  rw [Divergence.kids,ej,List.map_append,List.map_cons,List.map_cons,← slot.term] at full
  rw [Divergence.kids,es,List.map_append,List.map_cons,one] at drop
  rw [Divergence.kids,et,List.map_append,List.map_cons,← two,fro,
    show C.length = (A.map (valuation (M.take b)).o).length by rw [lc,List.length_map,count]] at lost
  obtain ⟨mem,y',U,eu,large⟩ := next_term lc (by rw [lc,List.length_map,count];exact le) full drop lt lost
  cases T' with
  | nil => simp at eu
  | cons j T' =>
    rw [List.map_cons] at eu
    rw [← (List.cons.inj eu).1] at large
    exact ⟨j,T',by rw [et,ec,List.append_assoc,List.singleton_append],tall_large (last.tall _ mem).2 large,large⟩

#print axioms next_term
#print axioms OldSlot.next_large
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
