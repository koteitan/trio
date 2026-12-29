import Inverse.VaultReturnNoNewTerm

/-! # Only an existing summand can account for the final reversal -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P D S : List T} {e f w : T}

theorem Outrun.old_term (win : Outrun L (D ++ [e])) (lost : ¬ Outrun L (D ++ f::S))
    (len : D.length < L.length) :
    ∃ z' R, L = D ++ z'::R ∧ e ≤ z' ∧ z' ≤ f := by
  induction D generalizing L with
  | nil =>
    cases L with
    | nil => simp at len
    | cons a L =>
      refine ⟨a,L,rfl,?_,le_of_not_gt (fun h => lost (.inr ⟨[],_,_,_,_,rfl,rfl,h⟩))⟩
      rcases win with ⟨u,T',eq⟩|⟨Q,A,B,x,y,eq,eq',lt⟩
      · cases eq
        exact le_rfl
      cases Q with
      | nil => cases eq;cases eq';exact lt.le
      | cons q Q => simp at eq'
  | cons d D ih =>
    cases L with
    | nil => simp at len
    | cons a L =>
      have sub : a = d ∧ Outrun L (D ++ [e]) := by
        rcases win with ⟨u,T',eq⟩|⟨Q,A,B,x,y,eq,eq',lt⟩
        · exact ⟨(List.cons.inj eq).1,.inl ⟨_,_,(List.cons.inj eq).2⟩⟩
        cases Q with
        | nil =>
          cases eq;cases eq'
          exact (lost (.inr ⟨[],_,_,_,_,rfl,rfl,lt⟩)).elim
        | cons q Q =>
          obtain ⟨ea,el⟩ := List.cons.inj eq
          obtain ⟨ed,er⟩ := List.cons.inj eq'
          exact ⟨ea.trans ed.symm,.inr ⟨Q,A,B,x,y,el,er,lt⟩⟩
      obtain ⟨rfl,hw⟩ := sub
      obtain ⟨z',R,eq,h⟩ := ih hw (fun h' => lost (h'.cons _)) (by simpa using len)
      exact ⟨z',R,by rw [eq];rfl,h⟩

structure OldTerm (M : Mat) (x a r u : Nat) (P : List T) (w : T) : Prop where
  gap : HeartGap M x a (r+1) u
  win : Outrun (P ++ [w]) (kids (M.take (a+u)) a)
  slot : ∃ A c z' R, CL (M.take (a+u)) a = A ++ [c] ∧ A.length ≤ P.length ∧
    P ++ [w] = A.map (valuation M).o ++ z'::R ∧
    (valuation (M.take (a+u))).o c ≤ z' ∧ z' ≤ (valuation M).o c ∧
    (valuation (M.take (a+u))).o c < (valuation M).o c ∧ Tall ((valuation M).v a) z'

def OldCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    (BeforeCut M i k a u P w ∨ OldTerm M (d+s) a r u P w) → False


theorem complete_of_old_cases (cases : OldCases) : Complete := by
  apply complete_of_final_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v alt
  apply cases M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v
  rcases alt with before|after
  · exact .inl before
  rcases after.gain with ⟨A,b,he,inc,_⟩|⟨b,R,slot,same,big,_⟩
  · right
    have len := congrArg List.length (v.finish.rows u v.finish.pos le_rfl)
    rw [Divergence.kids,he,List.length_map,List.length_map,List.length_append,List.length_singleton] at len
    have := v.bound
    obtain ⟨S,full,stable,_⟩ := extend H.std hv after.gap.size.le he
    have win := after.win
    have miss := last.lost
    rw [Divergence.kids,he,List.map_append,List.map_singleton,← stable] at win
    rw [Divergence.kids,full,List.map_append,List.map_cons] at miss
    obtain ⟨z',R,er,below,above⟩ := win.old_term miss (by simp;omega)
    exact ⟨after.gap,after.win,A,b,z',R,he,by omega,er,below,above,inc,(last.tall z' (by rw [er];simp)).2⟩
  exact (v.no_new H hv ht h hh ctx rise eq last hz after.gap after.win slot same big).elim


#print axioms complete_of_old_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
