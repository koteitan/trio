import Inverse.VaultReturnAtCut

/-! # Crossing the target after the first difference requires a high gain -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V : T} {L P R B : List T} {w : T}

theorem Outrun.pass (win : Outrun B L) (lose : ¬ Outrun B R) (ht : ∀ e ∈ B, Tall V e) :
    HighLoss V L R := by
  induction B generalizing L R with
  | nil =>
    rcases win with ⟨_,_,e⟩|⟨_,_,_,_,_,e,_⟩ <;> simp at e
  | cons x B ih =>
    cases R with
    | nil => exact (lose (.inl ⟨x,B,rfl⟩)).elim
    | cons y R =>
      have xy : x ≤ y := le_of_not_gt (fun l => lose (.inr ⟨[],_,_,_,_,rfl,rfl,l⟩))
      have high := tall_large (ht x List.mem_cons_self) xy
      cases L with
      | nil => exact .short high
      | cons z' L =>
        have step : z' < x ∨ z' = x ∧ Outrun B L := by
          rcases win with ⟨w,D,eq⟩|⟨Q,D,E,w,e,eq,er,lt⟩
          · obtain ⟨ex,eb⟩ := List.cons.inj eq
            exact .inr ⟨ex.symm,.inl ⟨w,D,eb⟩⟩
          cases Q with
          | nil =>
            cases eq;cases er;exact .inl lt
          | cons q Q =>
            obtain ⟨ex,eb⟩ := List.cons.inj eq
            obtain ⟨ez,el⟩ := List.cons.inj er
            exact .inr ⟨ez.trans ex.symm,.inr ⟨Q,D,E,w,e,eb,el,lt⟩⟩
        rcases step with l|⟨rfl,tail⟩
        · exact .greater high (l.trans_le xy)
        rcases xy.lt_or_eq with l|rfl
        · exact .greater high l
        exact .skip (ih tail (fun h => lose (h.cons _)) (fun e he => ht e (List.mem_cons_of_mem _ he)))

def RowGain (M : Mat) (a u : Nat) :=
  (∃ D c, CL (M.take u) a = D ++ [c] ∧
    (valuation (M.take u)).o c < (valuation M).o c ∧
    LargeAt ((valuation M).v a) ((valuation M).o c)) ∨
  (∃ c R, CL M a = CL (M.take u) a ++ c::R ∧
    kids M a = kids (M.take u) a ++ ((c::R).map (valuation M).o) ∧
    LargeAt ((valuation M).v a) ((valuation M).o c) ∧ Anc0 M a u)

theorem gain_of_loss (hs : standard M) (hv : Prior M) (ha : a < u) (hl : u < M.length)
    (loss : HighLoss ((valuation M).v a) (kids (M.take u) a) (kids M a)) :
    RowGain M a u := by
  have add (c : Nat) (R : List Nat) (e : CL M a = CL (M.take u) a ++ c::R)
      (v : kids M a = kids (M.take u) a ++ ((c::R).map (valuation M).o))
      (hi : LargeAt ((valuation M).v a) ((valuation M).o c)) : RowGain M a u := by
    refine .inr ⟨_,_,e,v,hi,growing_list hs hv ha hl ?_⟩
    intro eq
    have := congrArg List.length (eq.symm.trans e)
    simp at this
  rcases nil_or_snoc (CL (M.take u) a) with he|⟨D,c,he⟩
  · cases e : CL M a with
    | nil => simp only [Divergence.kids,he,e,List.map_nil] at loss;cases loss
    | cons c R =>
      simp only [Divergence.kids,he,e,List.map_cons,List.map_nil] at loss
      cases loss with
      | short hi => exact add c R (by rw [he,List.nil_append,e]) (by simp [Divergence.kids,he,e]) hi
  obtain ⟨S,eq,same,_⟩ := extend hs hv hl.le he
  simp only [Divergence.kids,he,eq,List.map_append,List.map_cons,List.map_nil,← same] at loss
  have tail := (loss.strip (fun _ _ => le_rfl)).2
  generalize el : (valuation (M.take u)).o c = x, er : (valuation M).o c = y at tail
  cases tail with
  | greater hi gt => exact .inl ⟨D,c,he,by rwa [el,er],by rwa [er]⟩
  | skip tail =>
    cases S with
    | nil => cases tail
    | cons d T =>
      cases tail with
      | short hi =>
        apply add d T _ _ hi
        · rw [he,List.append_assoc,List.singleton_append,eq]
        simp [Divergence.kids,he,eq,same,el,er]


#print axioms Outrun.pass
#print axioms gain_of_loss
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
