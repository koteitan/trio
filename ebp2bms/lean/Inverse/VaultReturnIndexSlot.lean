import Inverse.VaultReturnOldTriple

/-! # Propagating a change of index past an upgraded sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure IndexSlot (M : Mat) (rk : Bool → Nat → Nat) (x b a u m : Nat) : Prop where
  left : x+m ∈ children M x
  right : a+m ∈ children M a
  inside : m < u
  small : rk false (a+m) < rk true a
  above : (valuation M).v a < (valuation (M.take b)).v (x+m)
  lower : (valuation (M.take (a+u))).v (a+m) ≤ (valuation (M.take b)).v (x+m)
  upper : (valuation (M.take b)).v (x+m) ≤ (valuation M).v (a+m)
  inc : (valuation (M.take (a+u))).v (a+m) < (valuation M).v (a+m)

theorem strip_change {V U D E F : T}
    (ot : isOT E = true) (pos : V < E) (ab : Absorbs V U) (hi : U < D)
    (above : U < add V (Om E)) (low : add U (Om D) ≤ add V (Om E))
    (high : add V (Om E) ≤ add U (Om F)) (inc : add U (Om D) < add U (Om F)) :
    U < E ∧ D ≤ E ∧ E ≤ F ∧ D < F := by
  have eq : omega (Om E) = Om E := omega_psi_zz ((z_le _).trans_lt pos).ne' (isOT_psi_zz ot)
  have fix := ab (Om E) (isOT_psi_zz ot) (by rwa [eq])
  rw [eq] at fix
  rw [← fix] at low high
  have mono (p q : T) (lt : p < q) : add U (Om p) < add U (Om q) :=
    add_lt_add_left _ (psi_lt_psi_z_iff.mpr (.inl lt))
  have le : D ≤ E := le_of_not_gt fun h => low.not_gt (mono _ _ h)
  refine ⟨hi.trans_le le,le,le_of_not_gt (fun h => high.not_gt (mono _ _ h)),?_⟩
  rcases lt_trichotomy D F with lt|rfl|gt
  · exact lt
  · exact (lt_irrefl _ inc).elim
  exact (inc.asymm (mono _ _ gt)).elim

variable {P : List T} {E : T}

theorem OldSlot.index_slot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (gap : HeartGap M x a r u)
    (len : x+u < b) (bl : b < M.length)
    (f : OldSlot M x b i k a u m E)
    (ne : (valuation (M.take (a+u))).v (a+m) ≠ (valuation M).v (a+m)) :
    IndexSlot M rk x b a u m := by
  have := f.inside
  have al := gap.size
  have ca := (mem_children (cl_mem_children f.second)).2
  have ra := (rank_at_child h f.second).trans hr
  have small := (h.rank _ ca).1.trans (rank_at_child h f.second)
  have st := Sibling.take (i:=b) H.std
  have xl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left := f.term.trans (o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 xl)
  have above := f.tall.above
  rw [left,lev_psi] at above
  have low := lev_le_of_le f.low
  have high := lev_le_of_le f.high
  have old := Sibling.take (i:=a+u) H.std
  rw [left,o_cl_eq (consistent old.1 old.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),lev_psi,lev_psi] at low
  rw [left,(output h hh ca ra).1,lev_psi,lev_psi] at high
  exact ⟨f.left_child,cl_mem_children f.second,f.inside,small,above,low,high,(low.trans high).lt_of_ne ne⟩


#print axioms strip_change
#print axioms OldSlot.index_slot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
