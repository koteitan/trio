import Inverse.VaultReturnOpeningDrop

/-! # Strict growth through a last bump under the induction hypothesis on ranks -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace StrictTake

theorem sum_step {A B C D : List T} {x y : T} (l : ∀ t ∈ A ++ x::B, isOT t = true)
    (r : ∀ t ∈ C ++ y::D, isOT t = true) (tail : ∀ t ∈ B, t = z)
    (le : List.Forall₂ (· ≤ ·) A C) (lt : x < y) :
    sumN (A ++ x::B) < sumN (C ++ y::D) := by
  rw [List.append_cons] at l r
  rw [List.append_cons (as:=A),List.append_cons (as:=C)]
  have old := fun t ht => l t (List.mem_append_left _ ht)
  have new := fun t ht => r t (List.mem_append_left _ ht)
  have ha := fun t ht => old t (List.mem_append_left _ ht)
  have hc := fun t ht => new t (List.mem_append_left _ ht)
  rw [sumN_append_zs old _ tail]
  exact (sumN_snoc_lt ha hc (old _ (by simp)) (new _ (by simp))
    (sumN_le2 le ha hc) lt).trans_le (le_sumN_append _ _ new (fun _ ht => r _ (List.mem_append_right _ ht)))

theorem kids_step {A B : List Nat} {F G : Nat → T}
    (l : ∀ t ∈ children (M.take p) i, isOT (F t) = true)
    (r : ∀ t ∈ children M i, isOT (G t) = true)
    (tail : ∀ t ∈ B, F t = z) (row : children (M.take p) i = A ++ j::B)
    (le : ∀ t ∈ children (M.take p) i, F t ≤ G t) (lt : F j < G j) (P : List T)
    (op : ∀ t ∈ P, isOT t = true) :
    sumN (P ++ (children (M.take p) i).map F) < sumN (P ++ (children M i).map G) := by
  obtain ⟨D,ed⟩ : ∃ D, children M i = A ++ j::D := by
    rw [children_take] at row
    have e := AT0.filter_lt_split _ p (children_sorted M i)
    rw [row,List.append_assoc,List.cons_append] at e
    exact ⟨_,e⟩
  have old : ∀ t ∈ P ++ (children (M.take p) i).map F, isOT t = true := by
    simpa only [List.forall_mem_append,List.forall_mem_map] using And.intro op l
  have new : ∀ t ∈ P ++ (children M i).map G, isOT t = true := by
    simpa only [List.forall_mem_append,List.forall_mem_map] using And.intro op r
  rw [row,List.map_append,List.map_cons,← List.append_assoc] at old ⊢
  rw [ed,List.map_append,List.map_cons,← List.append_assoc] at new ⊢
  apply sum_step old new (by simpa only [List.forall_mem_map]) _ lt
  have h := forall2_map_le (l:=A) (f:=F) (g:=G)
    (fun d hd => le _ (by rw [row];exact List.mem_append_left _ hd))
  clear old new op
  induction P with
  | nil => exact h
  | cons a P ih => exact .cons le_rfl ih

theorem ranked_bump (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hi : i < (M.take p).length) (hr : rk false i < rk true n)
    (h₁ : entry (M.take p) 1 i ≠ 0) (h₂ : entry (M.take p) 2 i ≠ 0)
    {J R K : List Nat}
    (ch : children (M.take p) i = J ++ j :: R) (ec : col (M.take p) j = bump (M.take p) i)
    (end' : ∀ e ∈ R, col (M.take p) e ≠ bump (M.take p) i)
    (row : children (M.take p) j = K ++ [k])
    (step : rk true k < rk false i → (valuation (M.take p)).o k < (valuation M).o k) :
    (valuation (M.take p)).v i < (valuation M).v i := by
  have st := Sibling.take (i:=p) H.std
  have cons := consistent st.1 st.2
  have := H.len
  have ip : i < p := by rwa [← lenT H.len]
  have im : i < M.length := by omega
  have cj : j ∈ children (M.take p) i := by simp [ch]
  have ck : k ∈ children (M.take p) j := by simp [row]
  have jp := (mem_children cj).2
  rw [lenT H.len] at jp
  have parent : vOpt (valuation (M.take p)) (par (M.take p) 1 i) = vOpt (valuation M) (par M 1 i) := by
    rw [par_take M 1 _ ip]
    cases e : par M 1 i with
    | none => rfl
    | some m => exact (read_step H ip (par_lt _ _ _ _ e) (.inl e)).symm
  rw [entry_take M 1 ip] at h₁
  rw [entry_take M 2 ip] at h₂
  rw [col_take M jp,bump_take M ip] at ec
  rw [children_take,List.mem_filter] at cj ck
  have rank := ((h.rank i im).2.2 h₁).2.2 h₂
  have old := fun d (_ : d ∈ children (M.take p) i) => isOT_bumpTerm H.pre i d
  have new := h.bumps im hr h₁ h₂
  have mono (d) (hd : d ∈ children (M.take p) i) :
      bumpTerm (M.take p) (valuation (M.take p)) i d ≤ bumpTerm M (valuation M) i d := by
    rw [children_take,List.mem_filter] at hd
    exact bumpTerm_prefix_le ip (of_decide_eq_true hd.2)
      (fun hb e he ep => (grow H h hh ep).1 ((rank _ hd.1 hb e he).trans hr))
      (fun _ _ _ ep => H.pre.ot_o _ (by rwa [lenT H.len]))
      (fun hb e he => h.out e (mem_children he).2 ((rank _ hd.1 hb e he).trans hr))
  have less : bumpTerm (M.take p) (valuation (M.take p)) i j < bumpTerm M (valuation M) i j := by
    unfold bumpTerm
    rw [col_take M jp,bump_take M ip,if_pos ec,if_pos ec]
    have l := fun e (he : e ∈ children (M.take p) j) => H.pre.ot_o e (mem_children he).2
    have r := fun e (he : e ∈ children M j) =>
      h.out e (mem_children he).2 ((rank j cj.1 ec e he).trans hr)
    apply omega_lt_omega (isOT_sumN _ (List.forall_mem_map.mpr l)) (isOT_sumN _ (List.forall_mem_map.mpr r))
    apply kids_step l r (B:=[]) (by simp) row _ (step (rank _ cj.1 ec _ ck.1)) [] (by simp)
    intro e he
    rw [children_take,List.mem_filter] at he
    exact (grow H h hh (of_decide_eq_true he.2 : e < p)).1 ((rank _ cj.1 ec e he.1).trans hr)
  have lt := kids_step old new (fun e he => if_neg (end' e he)) ch mono less [one] (by simp [isOT_one])
  have ot := opt h im hr
  have left := isOT_sumN (one :: (children (M.take p) i).map (bumpTerm (M.take p) (valuation (M.take p)) i))
    (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr old⟩)
  have right := isOT_sumN (one :: (children M i).map (bumpTerm M (valuation M) i))
    (List.forall_mem_cons.mpr ⟨isOT_one,List.forall_mem_map.mpr new⟩)
  rw [(cons i hi).2,(h.cons i im).2,vRhs,vRhs,entry_take M 1 ip,entry_take M 2 ip,
    if_neg h₁,if_neg h₁,if_neg h₂,if_neg h₂,parent,sf_ot (isOT_add ot (isOT_omega left)),
    sf_ot (isOT_add ot (isOT_omega right))]
  exact add_lt_add_left _ (omega_lt_omega left right lt)

end StrictTake
#print axioms StrictTake.ranked_bump

#print axioms StrictTake.kids_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
