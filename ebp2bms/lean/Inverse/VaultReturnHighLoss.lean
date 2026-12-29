import Inverse.VaultReturnAllShield

/-! # Witnesses for a first excess above the successor level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L R B : List T} {V x y : T}

def LargeAt (V y : T) := add V (omega one) ≤ lev y

inductive HighLoss (V : T) : List T → List T → Prop
  | short {y : T} {R : List T} (hi : LargeAt V y) : HighLoss V [] (y::R)
  | greater {x y : T} {L R : List T} (hi : LargeAt V y) (gt : x < y) : HighLoss V (x::L) (y::R)
  | skip {x : T} {L R : List T} (tail : HighLoss V L R) : HighLoss V (x::L) (x::R)

theorem Outrun.cons (h : Outrun L R) (x : T) : Outrun (x::L) (x::R) := by
  rcases h with ⟨y,l,rfl⟩|⟨P,l,r,u,v,rfl,rfl,gt⟩
  · exact .inl ⟨y,l,rfl⟩
  exact .inr ⟨x::P,l,r,u,v,rfl,rfl,gt⟩

theorem tall_large (h : Tall V y) (le : y ≤ x) : LargeAt V x := by
  obtain ⟨W,eq,ge⟩ := h
  exact ((add_le_add_left _ ge).trans_eq eq.symm).trans (lev_le_of_le le)

theorem missed (lt : x < y) (ht : ∀ e ∈ P ++ [y], Tall V e)
    (h : ¬ Outrun (P ++ [y]) R) : HighLoss V (P ++ x::L) R := by
  induction P generalizing R with
  | nil =>
    cases R with
    | nil => exact (h (.inl ⟨_,[],rfl⟩)).elim
    | cons u r =>
      have le : y ≤ u := le_of_not_gt fun l => h (.inr ⟨[],[],r,y,u,rfl,rfl,l⟩)
      exact .greater (tall_large (ht _ (by simp)) le) (lt.trans_le le)
  | cons u P ih =>
    cases R with
    | nil => exact (h (.inl ⟨_,_,rfl⟩)).elim
    | cons v r =>
      rcases lt_trichotomy u v with l|rfl|g
      · exact .greater (tall_large (ht _ (by simp)) l.le) l
      · exact .skip (ih (fun _ he => ht _ (List.mem_cons_of_mem _ he)) (fun h' => h (h'.cons u)))
      exact (h (.inr ⟨[],_,r,u,v,rfl,rfl,g⟩)).elim

theorem Crossing.loss (c : Crossing M rk i k a q P y)
    (bad : ¬ Outrun (P ++ [y]) (kids M a)) :
    HighLoss ((valuation M).v a) (kids M i) (kids M a) := by
  obtain ⟨x,L,e,lt,_⟩ := c.drop
  rw [e]
  exact missed lt (fun e he => (c.tall e he).2) bad

theorem HighLoss.head (h : HighLoss V L R) (hr : Row R) :
    ∃ x r, R = x::r ∧ LargeAt V x := by
  induction h with
  | short hi | greater hi _ => exact ⟨_,_,rfl,hi⟩
  | skip _ ih =>
    obtain ⟨y,r,rfl,le⟩ := ih ⟨fun _ he => hr.1 _ (List.mem_cons_of_mem _ he),
      (List.pairwise_cons.mp hr.2).2⟩
    exact ⟨_,_,rfl,le.trans (lev_le_of_le ((List.pairwise_cons.mp hr.2).1 _ List.mem_cons_self))⟩

theorem HighLoss.truncate {A : List Nat} {f g : Nat → T}
    (h : HighLoss V (A.map f ++ L) R) (hr : Row R) (le : ∀ a ∈ A, g a ≤ f a) :
    HighLoss V (A.map g) R := by
  induction A generalizing R with
  | nil =>
    obtain ⟨x,r,rfl,hi⟩ := h.head hr
    exact .short hi
  | cons a A ih =>
    have ha := le a List.mem_cons_self
    simp only [List.map_cons,List.cons_append] at h ⊢
    cases h with
    | greater hi gt => exact .greater hi (ha.trans_lt gt)
    | skip tail =>
      rcases ha.lt_or_eq with lt|eq
      · obtain ⟨_,_,e,hi⟩ := (HighLoss.skip (x:=f a) tail).head hr
        cases e
        exact .greater hi lt
      rw [eq]
      exact .skip (ih tail ⟨fun _ he => hr.1 _ (List.mem_cons_of_mem _ he),
        (List.pairwise_cons.mp hr.2).2⟩ (fun _ he => le _ (List.mem_cons_of_mem _ he)))

theorem HighLoss.strip {A : List Nat} {f g : Nat → T}
    (h : HighLoss V (A.map f ++ L) (A.map g ++ R)) (le : ∀ a ∈ A, g a ≤ f a) :
    A.map f = A.map g ∧ HighLoss V L R := by
  induction A with
  | nil => exact ⟨rfl,h⟩
  | cons a A ih =>
    simp only [List.map_cons,List.cons_append] at h ⊢
    have ha := le a List.mem_cons_self
    have eq : f a = g a := by
      generalize f a = u, g a = v at h ha ⊢
      cases h with
      | greater _ lt => exact (lt.not_ge ha).elim
      | skip => rfl
    rw [eq] at h ⊢
    have tail : HighLoss V (A.map f ++ L) (A.map g ++ R) := by
      generalize g a = u at h
      cases h with
      | greater _ lt => exact (lt_irrefl _ lt).elim
      | skip h => exact h
    obtain ⟨e,h'⟩ := ih tail (fun _ he => le _ (List.mem_cons_of_mem _ he))
    exact ⟨by rw [e],h'⟩


#print axioms Crossing.loss
#print axioms HighLoss.truncate
#print axioms HighLoss.strip
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
