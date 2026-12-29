import Inverse.VaultReturnRisingCases

/-! # Track a reversal even at the successor of the current subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {P L R B : List T} {V x y : T}

inductive AboveLoss (V : T) : List T → List T → Prop
  | short {y : T} {R : List T} (hi : V < lev y) : AboveLoss V [] (y::R)
  | greater {x y : T} {L R : List T} (hi : V < lev y) (gt : x < y) : AboveLoss V (x::L) (y::R)
  | skip {x : T} {L R : List T} (tail : AboveLoss V L R) : AboveLoss V (x::L) (x::R)

theorem late_loss (lt : x < y) (ht : ∀ e ∈ P ++ [y], V < lev e)
    (h : ¬ Outrun (P ++ [y]) R) : AboveLoss V (P ++ x::L) R := by
  induction P generalizing R with
  | nil =>
    cases R with
    | nil => exact (h (.inl ⟨_,[],rfl⟩)).elim
    | cons u r =>
      have le : y ≤ u := le_of_not_gt fun l => h (.inr ⟨[],[],r,y,u,rfl,rfl,l⟩)
      exact .greater ((ht _ (by simp)).trans_le (lev_le_of_le le)) (lt.trans_le le)
  | cons u P ih =>
    cases R with
    | nil => exact (h (.inl ⟨_,_,rfl⟩)).elim
    | cons v r =>
      rcases lt_trichotomy u v with l|rfl|g
      · exact .greater ((ht _ (by simp)).trans_le (lev_le_of_le l.le)) l
      · exact .skip (ih (fun _ he => ht _ (List.mem_cons_of_mem _ he)) (fun h' => h (h'.cons u)))
      exact (h (.inr ⟨[],_,r,u,v,rfl,rfl,g⟩)).elim

theorem AboveLoss.head (h : AboveLoss V L R) (hr : Row R) :
    ∃ x r, R = x::r ∧ V < lev x := by
  induction h with
  | short hi | greater hi _ => exact ⟨_,_,rfl,hi⟩
  | skip _ ih =>
    obtain ⟨y,r,rfl,le⟩ := ih ⟨fun _ he => hr.1 _ (List.mem_cons_of_mem _ he),
      (List.pairwise_cons.mp hr.2).2⟩
    exact ⟨_,_,rfl,le.trans_le (lev_le_of_le ((List.pairwise_cons.mp hr.2).1 _ List.mem_cons_self))⟩

theorem AboveLoss.truncate {A : List Nat} {f g : Nat → T}
    (h : AboveLoss V (A.map f ++ L) R) (hr : Row R) (le : ∀ a ∈ A, g a ≤ f a) :
    AboveLoss V (A.map g) R := by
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
      · obtain ⟨_,_,e,hi⟩ := (AboveLoss.skip (x:=f a) tail).head hr
        cases e
        exact .greater hi lt
      rw [eq]
      exact .skip (ih tail ⟨fun _ he => hr.1 _ (List.mem_cons_of_mem _ he),
        (List.pairwise_cons.mp hr.2).2⟩ (fun _ he => le _ (List.mem_cons_of_mem _ he)))

theorem AboveLoss.strip {A : List Nat} {f g : Nat → T}
    (h : AboveLoss V (A.map f ++ L) (A.map g ++ R)) (le : ∀ a ∈ A, g a ≤ f a) :
    A.map f = A.map g ∧ AboveLoss V L R := by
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
    have tail : AboveLoss V (A.map f ++ L) (A.map g ++ R) := by
      generalize g a = u at h
      cases h with
      | greater _ lt => exact (lt_irrefl _ lt).elim
      | skip h => exact h
    obtain ⟨e,h'⟩ := ih tail (fun _ he => le _ (List.mem_cons_of_mem _ he))
    exact ⟨by rw [e],h'⟩


theorem AboveLoss.irrefl {V : T} {L : List T} : ¬ AboveLoss V L L := by
  induction L with
  | nil => intro h;cases h
  | cons x l ih =>
    intro h
    cases h with
    | greater _ lt => exact lt_irrefl _ lt
    | skip h => exact ih h

theorem AboveLoss.cut (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hi : rk true i < rk true n) (ha : rk true a < rk true n) (hl : a < M.length)
    (ht : t < M.length) (loss : AboveLoss ((valuation M).v a) (kids M i) (kids M a)) :
    AboveLoss ((valuation M).v a) (kids (M.take t) i) (kids M a) := by
  obtain ⟨L,e⟩ := cl_extend H.std hv ht.le i
  rw [Divergence.kids,e,List.map_append] at loss
  apply loss.truncate (earlier_row h hh hl ha)
  intro c hc
  have hm : c ∈ CL M i := by rw [e];exact List.mem_append_left _ hc
  have := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at this
  have := H.len
  exact (prior_le H.std hv (by omega) (by omega : t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).1 ((rank_at_child h hm).trans hi))



#print axioms late_loss
#print axioms AboveLoss.cut
#print axioms AboveLoss.strip
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
