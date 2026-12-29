import Inverse.VaultReturnEdge

/-! # Equality of the two label rows at a return

An equal subscript forces the same middle row. In particular the
shift in ArgDomCore will be a shift in depth only.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {ρ : Valn}

theorem return_rows (hs : standard M) (h : Ready M ρ rk i)
    (re : Reentry M i j d k) (hr : rk true k < rk true i)
    (eq : ρ.v k = ρ.v i) (hn : CL M k ≠ []) :
    entry M 1 i = entry M 1 k ∧ entry M 2 i = 0 ∧ entry M 2 k = 0 := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  have I := X.toSInv
  have hF := re.first
  have hk := re.2.1
  have hm := (mem_children hk).2
  have he := hF.low
  have hdk := (mem_children hk).1
  have hid : i < d := by
    obtain ⟨q,hq,_,ha,_⟩ := re.2.2.2
    exact (mem_children hq).1.trans_le ha.le
  have hik := hid.trans hdk
  have h₂ : entry M 2 k = 0 := by
    have := re.1.rise hid.ne'
    by_contra hn
    have := J _ _ hn (mem_children_iff.mp hk).2
    omega
  refine ⟨?_,hF.zero I,h₂⟩
  by_contra hne
  have hs' : entry M 1 k < entry M 1 i := by omega
  have hi := (h.rank i h.size).1
  have hkr := (h.rank k hm).1.trans hr
  have hnz : entry M 1 i ≠ 0 := by omega
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero hnz)
  have hmi := anc0_of_par M 1 m i hp
  have hmk := hmi.trans hF.path
  have hml := par_lt _ _ _ _ hp
  have hrm := (((h.rank i h.size).2.2 hnz).1 _ hp).trans hi
  have hrow := T0H10Core.par1_row_eq_succ X.r1s hp
  have hlt := h.higher _ i m le_rfl hi h.size hnz hp
  apply hlt.not_ge
  rw [← eq]
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hm).2,vRhs,if_pos hz];exact z_le _
  have above (g) (ha : Anc0 M g k) (hgi : g < i) (hle : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g m := by
    have hg : Anc0 M g i := by
      rcases anc0_total ha hF.path with h|h
      · exact h
      exact (hgi.not_ge h.le).elim
    obtain ⟨m',hp',_,ha'⟩ := par1_near hg hgi.ne (by omega)
    rw [hp] at hp'
    cases hp'
    exact ha'
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha (hF.weak (.refl _) hg hgk) h₁.le
    have hw := (le1_window hm ha).mp (le1_par1_up ⟨by omega,by omega,.refl⟩ hg hm)
    have guard := (le1_window (hml.trans h.size) hgm).mpr
      (fun t ht ha hc => hw t ht (ha.trans hmk) hc)
    have hlt := strict_guard h guard (by intro he;subst g;omega) hrm
    have hot := opt h hm hkr
    rw [(h.cons _ hm).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt ρ (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,rfl|⟨ha,hgk⟩⟩ := upg_facts hu
    · exact (hn (forward hs hk hu).2).elim
    rw [upgraded h hm hkr hz h₂ hu]
    have hgm := above g ha (hF.upgrade I (.refl _) hu hgk) h₁.le
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hm hu ha hgk m hgm hmk (by omega)).2 hrm


/-- All intermediate right-visible columns of the return have
a strictly larger middle entry. -/
theorem spine_ok (f : First M i k) (hik : i < k) (hk : k < M.length) :
    TRIO.SpineOK ((M.drop (i+1)).take (k-(i+1))) (entry M 0 k) (entry M 1 i+1) := by
  intro U V col' he hlt hV
  have len := congrArg List.length he
  simp only [List.length_take,List.length_drop,List.length_append,List.length_cons] at len
  let a := i+1+U.length
  have hia : i < a := by unfold a;omega
  have hak : a < k := by unfold a;omega
  have hc : col M a = col' := by
    have h : ((M.drop (i+1)).take (k-(i+1)))[U.length]'(by rw [he];simp) = col' := by
      simp [he]
    rw [List.getElem_take,List.getElem_drop] at h
    rw [col_getElem' (by omega : a < M.length)]
    exact h
  have ha : Anc0 M a k := by
    have deeper (b) (hb : a < b) (hbk : b ≤ k) : entry M 0 a < entry M 0 b := by
      have h₀ : entry M 0 a = col'.1 := congrArg Prod.fst hc
      rw [h₀]
      rcases hbk.eq_or_lt with rfl|h
      · exact hlt
      let q := b-(i+1)
      have hq : q < ((M.drop (i+1)).take (k-(i+1))).length := by
        simp only [List.length_take,List.length_drop]
        unfold a at hb
        unfold q
        omega
      have hm : ((M.drop (i+1)).take (k-(i+1)))[q] ∈ V := by
        have hq' : U.length < q := by unfold a at hb;unfold q;omega
        simp only [he,List.getElem_append_right (le_of_lt hq'),
          List.getElem_cons,show q-U.length ≠ 0 by omega,↓reduceDIte,List.getElem_mem]
      have hv := hV _ hm
      rw [List.getElem_take,List.getElem_drop,← col_getElem' (show i+1+q < M.length by
        unfold q;unfold a at hb;omega),show i+1+q = b by unfold q;unfold a at hb;omega] at hv
      exact hv
    suffices ∀ b, a ≤ b → b ≤ k → Anc0 M a b from this k hak.le le_rfl
    intro b hb
    induction b,hb using Nat.le_induction with
    | base => exact fun _ => .refl _
    | succ b h ih =>
      intro hb
      exact anc0_next (ih (by omega)) (deeper _ (by omega) hb)
  have rise := f.high a (anc_between f.path a hia.le hak.le) ha hia.ne' hak.ne
  have h₁ : entry M 1 a = col'.2.1 := congrArg (fun x => x.2.1) hc
  omega


/-- On a prefix ending inside the return, Core bounds the entire
right argument by the translation of the left argument. -/
theorem core_prefix (hs : standard M) (f : First M i k) (hik : i < k)
    (hk : k+t < M.length) (hm : entry M 1 i = entry M 1 k)
    (hb : entry M 2 i = entry M 2 k)
    (deep : ∀ r, k < r → r ≤ k+t → entry M 0 k < entry M 0 r) :
    TRIO.sle ((M.drop (k+1)).take t) (TRIO.shiftr01 (entry M 0 k - entry M 0 i) 0
      ((M.drop (i+1)).take (k+t-i))) := by
  let e := entry M 0 k - entry M 0 i
  let A := (M.drop (i+1)).take (k-(i+1))
  let B := (M.drop (k+1)).take t
  let P := M.take (k+t+1)
  have hdep := anc0_e0_lt f.path hik.ne
  have he : entry M 0 i + e = entry M 0 k := by unfold e;omega
  have hcol : col M k = (entry M 0 i+e,entry M 1 i+0,entry M 2 i) := by
    rw [col_eq_entries,he,hm,hb,Nat.add_zero]
  have hcut : P = M.take k ++ col M k :: B := by
    unfold P B
    rw [show k+t+1 = k+1+t by omega,List.take_add (i:=k+1),List.take_succ_eq_append_getElem (by omega : k < M.length),
      ← col_getElem' (by omega : k < M.length)]
    simp
  have ha : M.take k = M.take i ++ col M i :: A := by
    have hh := List.take_add (l:=M) (i:=i+1) (j:=k-(i+1))
    rw [show i+1+(k-(i+1)) = k by omega,List.take_succ_eq_append_getElem (by omega : i < M.length),
      ← col_getElem' (by omega : i < M.length)] at hh
    simpa [A] using hh
  have hAB : (M.drop (i+1)).take (k+t-i) = A ++ col M k :: B := by
    have eq : P = M.take (i+1) ++ (M.drop (i+1)).take (k+t-i) := by
      rw [← List.take_add,show i+1+(k+t-i) = k+t+1 by omega]
    have hc := hcut
    rw [ha, List.append_assoc,List.cons_append] at hc
    rw [eq,List.take_succ_eq_append_getElem (by omega : i < M.length),
      ← col_getElem' (by omega : i < M.length),List.append_assoc,List.singleton_append] at hc
    exact (List.cons.inj (List.append_cancel_left hc)).2
  have hP : P ≠ [] := by rw [hcut];simp
  have core := T0H10Core.core_of_std (Sibling.take hs).1 hP
  have hmat : P = (M.take i ++ (entry M 0 i,entry M 1 i,entry M 2 i) ::
      (A ++ (entry M 0 i+e,entry M 1 i+0,entry M 2 i) :: (B ++ []))) ++ [] := by
    rw [hcut,ha,hcol,col_eq_entries M i]
    simp
  have hA : ∀ q ∈ A, entry M 0 i < q.1 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hq
    unfold A at hr ⊢
    rw [List.length_take] at hr
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : i+1+r < M.length)]
    exact anc0_interval f.path _ (by omega) (by omega)
  have hB : ∀ q ∈ B, entry M 0 i+e < q.1 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hq
    unfold B at hr ⊢
    rw [List.length_take] at hr
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : k+1+r < M.length),he]
    exact deep _ (by omega) (by omega)
  have H := core hmat (by omega) (.inl rfl) hA hB (by simp) (.inl rfl) (.inl rfl)
    (by rw [he];exact spine_ok f hik (by omega))
  rw [TRIO.hshift_f0,List.append_nil] at H
  rw [hAB,hcol]
  exact H

theorem sle_at {L R : Mat} (h : TRIO.sle L R) (hl : t < L.length) (hr : t < R.length)
    (he : ∀ a, a < t → col L a = col R a) :
    TRIO.collt (col L t) (col R t) ∨ col L t = col R t := by
  induction t generalizing L R with
  | zero =>
    cases L with
    | nil => simp at hl
    | cons x l =>
      cases R with
      | nil => simp at hr
      | cons y r =>
        exact (TRIO.sle_cons_cons.mp h).imp id And.left
  | succ t ih =>
    cases L with
    | nil => simp at hl
    | cons x l =>
      cases R with
      | nil => simp at hr
      | cons y r =>
        have heq : x = y := he 0 (by omega)
        subst y
        have hh := (TRIO.sle_cons_cons.mp h).resolve_left (by simp [TRIO.collt])
        exact ih hh.2 (by simpa using hl) (by simpa using hr)
          (fun a ha => he (a+1) (by omega))

abbrev translateCol (M : Mat) (i k r : Nat) :=
  (entry M 0 (i+r) + (entry M 0 k - entry M 0 i),entry M 1 (i+r),entry M 2 (i+r))

theorem deep_left (f : First M i k) (hik : i < k) (he : Aligned M i k t) :
    ∀ x, i < x → x ≤ i+t → entry M 0 i < entry M 0 x := by
  have hd := anc0_e0_lt f.path hik.ne
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hxt
    by_cases h : x ≤ k
    · exact anc0_interval f.path _ hx h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ x by omega)
    have := ih (i+r) (by omega) (by omega) (by omega)
    have := (he r (by omega)).1
    omega

theorem raw_return (hs : standard M) (f : First M i k) (hik : i < k)
    (ht : 0 < t) (hl : k+t < M.length) (he : Aligned M i k t) :
    TRIO.collt (col M (k+t)) (translateCol M i k t) ∨
      col M (k+t) = translateCol M i k t := by
  have hd := anc0_e0_lt f.path hik.ne
  have high := deep_left f hik he
  by_cases hlast : entry M 0 k < entry M 0 (k+t)
  case neg =>
    left
    have := high (i+t) (by omega) le_rfl
    exact Or.inl (show entry M 0 (k+t) < entry M 0 (i+t) + (entry M 0 k - entry M 0 i) by omega)
  have deep (r) (hr : k < r) (hr' : r ≤ k+t) : entry M 0 k < entry M 0 r := by
    rcases hr'.eq_or_lt with h|h
    · rwa [h]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr.le
    have := high (i+a) (by omega) (by omega)
    have := (he a (by omega)).1
    omega
  have h := core_prefix hs f hik hl (he 0 ht).2.1 (he 0 ht).2.2 deep
  let L := (M.drop (k+1)).take t
  let R := TRIO.shiftr01 (entry M 0 k - entry M 0 i) 0 ((M.drop (i+1)).take (k+t-i))
  have lenL : t ≤ L.length := by simp [L];omega
  have lenR : t ≤ R.length := by simp [R,TRIO.shiftr01];omega
  have left (u) (hu : u < t) : col L u = col M (k+(u+1)) := by
    rw [col_getElem' (hu.trans_le lenL)]
    unfold L
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : k+1+u < M.length),
      show k+1+u = k+(u+1) by omega]
  have right (u) (hu : u < t) : col R u = translateCol M i k (u+1) := by
    rw [col_getElem' (hu.trans_le lenR)]
    unfold R TRIO.shiftr01
    rw [List.getElem_map,List.getElem_take,List.getElem_drop,
      ← col_getElem' (by omega : i+1+u < M.length),show i+1+u = i+(u+1) by omega]
    rfl
  have heq (a) (ha : a < t-1) : col L a = col R a := by
    rw [left _ (by omega),right _ (by omega),col_eq_entries]
    obtain ⟨h₀,h₁,h₂⟩ := he (a+1) (by omega)
    simp only [translateCol,Prod.mk.injEq]
    omega
  have hh := sle_at h (by omega : t-1 < L.length) (by omega : t-1 < R.length) heq
  rwa [left _ (by omega),right _ (by omega),show t-1+1 = t by omega] at hh

structure ReturnGap (M : Mat) (i k t : Nat) : Prop where
  before : i < k
  pos : 0 < t
  size : k+t < M.length
  same : Aligned M i k t
  drop : TRIO.collt (col M (k+t)) (translateCol M i k t)

theorem compare_return (hs : standard M) (h : Ready M ρ rk i)
    (re : Reentry M i j d k) (hr : rk true k < rk true i)
    (eq : ρ.v k = ρ.v i) (hn : CL M k ≠ []) :
    Aligned M i k (M.length-k) ∨ ∃ t, ReturnGap M i k t := by
  classical
  obtain ⟨hm,hi,hk⟩ := return_rows hs h re hr eq hn
  have hik := re.1.1.le.trans_lt (mem_children re.2.1).1
  have hd := anc0_e0_lt re.first.path hik.ne
  by_cases h : Aligned M i k (M.length-k)
  · exact .inl h
  right
  have bad : ∃ t, t < M.length-k ∧ col M (k+t) ≠ translateCol M i k t := by
    by_contra! he
    apply h
    intro t ht
    have ht' := he t ht
    rw [col_eq_entries] at ht'
    simp only [translateCol,Prod.mk.injEq] at ht'
    omega
  let t := Nat.find bad
  have spec : t < M.length-k ∧ col M (k+t) ≠ translateCol M i k t := Nat.find_spec bad
  have ht : 0 < t := by
    by_contra! he
    apply spec.2
    rw [show t = 0 by omega,col_eq_entries]
    simp only [translateCol,Nat.add_zero,Prod.mk.injEq]
    omega
  have same : Aligned M i k t := by
    intro u hu
    have he : col M (k+u) = translateCol M i k u := by
      by_contra h
      exact Nat.find_min bad hu ⟨by omega,h⟩
    rw [col_eq_entries] at he
    simp only [translateCol,Prod.mk.injEq] at he
    omega
  exact ⟨t,hik,ht,by omega,same,
    (raw_return hs re.first hik ht (by omega) same).resolve_right spec.2⟩

#print axioms return_rows
#print axioms spine_ok
#print axioms raw_return
#print axioms compare_return
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
