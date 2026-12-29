import Inverse.VaultReturnShiftGrow

/-! # Only the last branch under a bottom-one column can grow -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem stable_earlier (hs : standard M) (hv : Prior M) (hl : p ≤ M.length)
    (top : entry (M.take p) 2 i ≠ 0) (ch : j ∈ children (M.take p) i)
    (later : k ∈ children (M.take p) i) (lt : j < k)
    (path : Anc0 (M.take p) j d) (dl : d < p) :
    (valuation (M.take p)).o d = (valuation M).o d := by
  rw [children_take,List.mem_filter] at ch later
  have jp : j < p := of_decide_eq_true ch.2
  have kp : k < p := of_decide_eq_true later.2
  have := (mem_children ch.1).1
  rw [entry_take M 2 (by omega)] at top
  suffices ∀ b, p ≤ b → b ≤ M.length →
      (valuation (M.take p)).o d = (valuation (M.take b)).o d by
    simpa using this M.length hl le_rfl
  intro b le
  induction b,le using Nat.le_induction with
  | base => intro; rfl
  | succ b le ih =>
    intro bl
    have eq : (M.take (b+1)).take b = M.take b := by rw [List.take_take,min_eq_left (by omega)]
    have H : Data (M.take (b+1)) b :=
      ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [eq];exact (hv b (by omega)).1.1⟩
    refine (ih (by omega)).trans ?_
    rw [← eq]
    symm
    apply (H.agree (by omega : d < b)).1
    intro moved
    have I := H.inv
    apply chg_only_last H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab
      (by rw [entry_take M 2 (by omega : i < b+1)];exact top)
      (by rw [children_take,List.mem_filter];exact ⟨ch.1,decide_eq_true (by omega)⟩ :
        j ∈ children (M.take (b+1)) i)
      (by rw [eq,children_take,List.mem_filter];exact ⟨later.1,decide_eq_true (by omega)⟩)
      lt moved
    exact anc0_to_take ((anc0_congr_le (B:=d)
      (fun _ h => par_take M 0 _ (by omega : _ < p)) le_rfl).mp path) (by omega)

theorem grew_last (hs : standard M) (hv : Prior M) (hl : p ≤ M.length)
    (top : entry (M.take p) 2 i ≠ 0) (ch : j ∈ children (M.take p) i)
    (path : Anc0 (M.take p) j d) (dl : d < p)
    (inc : (valuation (M.take p)).o d < (valuation M).o d) :
    ∃ A, children (M.take p) i = A ++ [j] := by
  obtain ⟨A,B,e⟩ := List.append_of_mem ch
  cases B with
  | nil => exact ⟨A,e⟩
  | cons k B =>
    have ord := children_sorted (M.take p) i
    rw [e] at ord
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 k List.mem_cons_self
    exact (inc.ne (stable_earlier hs hv hl top ch (by simp [e]) lt path dl)).elim

variable {V U : T}

theorem ShiftGrows.le (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (dl : d < (M.take p).length) (g : ShiftGrows M p V U d) :
    sh V U ((valuation (M.take p)).o d) ≤ (valuation M).o d := by
  rcases g with e|l
  · rw [e]
    rw [List.length_take] at dl
    have h := prior_le hs hv (by omega : d < p) (by omega : p ≤ M.length-1) (by omega)
    exact h.trans ((Truncation.erase hs (by omega : M.length-1+1 = M.length) hg
      (hv _ (by omega)).1.1.ot_o).2 d (by omega)).1
  exact l.le

theorem map_sum_le {F G : Nat → T}
    (l : ∀ t ∈ children (M.take p) i, isOT (F t) = true)
    (r : ∀ t ∈ children M i, isOT (G t) = true)
    (le : ∀ t ∈ children (M.take p) i, F t ≤ G t) :
    sumN ((children (M.take p) i).map F) ≤ sumN ((children M i).map G) := by
  obtain ⟨R,eq⟩ : ∃ R, children M i = children (M.take p) i ++ R := by
    rw [children_take]
    exact ⟨_,AT0.filter_lt_split _ p (children_sorted M i)⟩
  rw [eq] at r ⊢
  rw [List.forall_mem_append] at r
  rw [List.map_append]
  exact (sumN_le2 (forall2_map_le le) (List.forall_mem_map.mpr l)
    (List.forall_mem_map.mpr r.1)).trans
    (le_sumN_append _ _ (List.forall_mem_map.mpr r.1) (List.forall_mem_map.mpr r.2))

theorem shift_bump_le (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (hj : j ∈ children (M.take p) i)
    (step : col (M.take p) j = bump (M.take p) i → ∀ k ∈ children (M.take p) j, ShiftGrows M p V U k) :
    sh V U (bumpTerm (M.take p) (valuation (M.take p)) i j) ≤ bumpTerm M (valuation M) i j := by
  have := (mem_children hj).1
  have jp := (mem_children hj).2
  rw [List.length_take] at jp
  have eq : col (M.take p) j = bump (M.take p) i ↔ col M j = bump M i := by
    rw [col_take M (by omega),bump_take M (by omega)]
  unfold bumpTerm
  by_cases hb : col (M.take p) j = bump (M.take p) i
  · have old := fun k (h : k ∈ children (M.take p) j) => (hv p hl).1.1.ot_o k (mem_children h).2
    have new := fun k (h : k ∈ children M j) => hg.ot_o k (mem_children h).2
    have terms : ∀ t ∈ (children (M.take p) j).map (valuation (M.take p)).o, isOT t = true := List.forall_mem_map.mpr old
    rw [if_pos hb,if_pos (eq.mp hb),sh_omega v u lt (isOT_sumN _ terms),sh_sumN v u lt terms,List.map_map]
    have sub : ∀ k ∈ children (M.take p) j, isOT ((sh V U ∘ (valuation (M.take p)).o) k) = true := fun k h => isOT_sh v u lt (old k h)
    exact omega_le_omega (isOT_sumN _ (List.forall_mem_map.mpr sub))
      (isOT_sumN _ (List.forall_mem_map.mpr new))
      (map_sum_le sub new (fun k h => (step hb k h).le hs hv hg hl (mem_children h).2))
  rw [if_neg hb,if_neg (mt eq.mpr hb),sh_z]

#print axioms shift_bump_le
#print axioms grew_last
#print axioms ShiftGrows.le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
