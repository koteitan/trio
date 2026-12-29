import Inverse.VaultReturnStrictPath

/-! # A new summand can win only after an unchanged prefix on the left -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem strict_range (hs : standard M) (hv : Prior M) (hi : i < u) (hu : u < b)
    (hl : b < M.length) (path : Anc0 M i u) :
    (valuation (M.take u)).o i < (valuation (M.take b)).o i := by
  have ht : (M.take (u+1)).take u = M.take u := by rw [List.take_take,min_eq_left (by omega)]
  have H : Data (M.take (u+1)) u :=
    ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  have step := StrictTake.active H (hv _ (by omega)).1.1 (anc0_to_take path (by omega)) hi
  rw [ht] at step
  exact step.trans_le (prior_le hs hv (by omega) hu hl)

variable {P R B L : List T} {w e V U : T}

theorem Outrun.extra (win : Outrun (P ++ [w]) L) (lose : ¬ Outrun (P ++ [w]) (L ++ e::R)) :
    (P ++ [w]).take L.length = L ∧ L.length ≤ P.length ∧
      ∃ v S, P ++ [w] = L ++ v::S ∧ v ≤ e := by
  rcases win with ⟨v,S,eq⟩|⟨Q,A,C,v,u,eq,h,lt⟩
  · have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    exact ⟨by rw [eq,List.take_left],by omega,v,S,eq,le_of_not_gt
      fun l => lose (.inr ⟨L,S,R,v,e,eq,rfl,l⟩)⟩
  exact (lose (.inr ⟨Q,A,C ++ e::R,v,u,eq,by rw [h,List.append_assoc,List.cons_append],lt⟩)).elim

theorem undo_fixed (v : isOT V = true) (u : isOT U = true) (le : V ≤ U)
    (row : ∀ e ∈ L, isOT e = true) (ot : ∀ e ∈ P, isOT e = true)
    (fix : P.map (sh V U) = P) (eq : L.map (sh V U) = P) : L = P := by
  induction L generalizing P with
  | nil => exact eq
  | cons b L ih =>
    cases P with
    | nil => cases eq
    | cons a P =>
      simp only [List.map_cons,List.cons.injEq] at eq fix
      exact congrArg₂ List.cons (sh_inj v u le (row _ List.mem_cons_self)
        (ot _ List.mem_cons_self) (eq.1.trans fix.1.symm))
        (ih (fun _ h => row _ (List.mem_cons_of_mem _ h)) (fun _ h => ot _ (List.mem_cons_of_mem _ h))
          fix.2 eq.2)

theorem FinalReplay.extra (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y < M.length) (hr : rk true y < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (win : Outrun (P ++ [w]) (kids (M.take (a+t)) a))
    (eq : kids M a = kids (M.take (a+t)) a ++ e::R) :
    kids (M.take (x+t)) x = kids (M.take (a+t)) a ∧
      ∃ z' S, P ++ [w] = kids (M.take (x+t)) x ++ z'::S ∧ z' ≤ e := by
  have lose := last.lost
  rw [eq] at lose
  obtain ⟨same,len,next⟩ := win.extra lose
  rw [List.take_append_of_le_length len] at same
  have := v.finish.before
  have := v.finish.size
  have old := short_row hs hv v.finish.pos (by omega : x+t < M.length)
  have equal : kids (M.take (x+t)) x = kids (M.take (a+t)) a := by
    have sa := (h.rank _ last.size).1.trans (last.smaller.trans (last.path.rank.trans_lt hr))
    apply undo_fixed (h.sub _ hy ((h.rank _ hy).1.trans hr)) (h.sub _ last.size sa) v.finish.ge
      (fun _ he => (old.1 _ he).1) _ _ (v.finish.rows t v.finish.pos le_rfl).symm
    · intro d hd
      rw [← same] at hd
      exact (last.sorted.1 _ (List.mem_append_left _ (List.mem_of_mem_take hd))).1
    rw [← same,List.map_take,v.fixed]
  exact ⟨equal,by rwa [equal]⟩


#print axioms strict_range
#print axioms FinalReplay.extra
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
