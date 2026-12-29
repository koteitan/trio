import Inverse.VaultReturnFinalReplay

/-! # Pointwise comparison of a prefix with a longer evaluation -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



inductive RowLe : List T → List T → Prop
  | nil {R} : RowLe [] R
  | cons {x y : T} {L R} (le : x ≤ y) (tail : RowLe L R) : RowLe (x::L) (y::R)

variable {A B L P R : List T} {V U W w e : T}

theorem RowLe.of_map {l : List Nat} {f g : Nat → T} (le : ∀ c ∈ l, f c ≤ g c) :
    RowLe (l.map f) (l.map g ++ R) := by
  induction l with
  | nil => exact .nil
  | cons c l ih => exact .cons (le c List.mem_cons_self) (ih (fun _ h => le _ (List.mem_cons_of_mem _ h)))

theorem shorter_row (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (ht : t < M.length) :
    RowLe (kids (M.take t) i) (kids M i) := by
  obtain ⟨R,e⟩ := cl_extend H.std hv ht.le i
  rw [Divergence.kids,Divergence.kids,e,List.map_append]
  apply RowLe.of_map
  intro c hc
  have hm : c ∈ CL M i := by rw [e];exact List.mem_append_left _ hc
  have := (mem_children (cl_mem_children hc)).2
  rw [List.length_take] at this
  have := H.len
  exact (prior_le H.std hv (by omega) (by omega : t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).1 ((rank_at_child h hm).trans hr))

theorem RowLe.last (hV : isOT V = true) (hU : isOT U = true) (hW : isOT W = true)
    (vu : V ≤ U) (vw : V ≤ W)
    (ot : ∀ x ∈ A, isOT x = true) (sorted : ∀ x ∈ P, isOT x = true)
    (fix : P.map (sh V W) = P)
    (bound : A.length ≤ P.length+1) (le : RowLe (A.map (sh V U)) (P ++ e::R))
    (lt : e < w) (lost : ¬ Outrun (P ++ [w]) (A.map (sh V W))) :
    ∃ x, A = P ++ [x] ∧ sh V U x < w ∧ w ≤ sh V W x := by
  induction A generalizing P with
  | nil =>
    cases P with
    | nil => exact (lost (.inl ⟨w,[],rfl⟩)).elim
    | cons p P => exact (lost (.inl ⟨p,_,rfl⟩)).elim
  | cons a A ih =>
    have ha := ot _ List.mem_cons_self
    cases P with
    | nil =>
      cases A with
      | cons b B => simp at bound
      | nil =>
        cases le with
        | cons l _ =>
          exact ⟨a,rfl,l.trans_lt lt,le_of_not_gt fun h => lost (.inr ⟨[],[],[],w,_,rfl,rfl,h⟩)⟩
    | cons p P =>
      simp only [List.map_cons,List.cons.injEq] at fix
      cases le with
      | cons l tail =>
        have hp := sorted _ List.mem_cons_self
        have ap := (le_sh hV hU vu ha).trans l
        have eq : a = p := by
          rcases ap.lt_or_eq with h'|h'
          · have less := (sh_lt_sh hV hW vw ha hp h').trans_eq fix.1
            exact (lost (.inr ⟨[],_,_,_,_,rfl,rfl,less⟩)).elim
          exact h'
        subst a
        simp only [List.map_cons,fix.1,List.cons_append] at lost
        obtain ⟨x,he,hx⟩ := ih (fun _ h => ot _ (List.mem_cons_of_mem _ h))
          (fun _ h => sorted _ (List.mem_cons_of_mem _ h)) fix.2
          (by simp only [List.length_cons] at bound;omega) tail (fun h => lost (h.cons p))
        exact ⟨x,by rw [he];rfl,hx⟩


#print axioms shorter_row
#print axioms RowLe.last
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
