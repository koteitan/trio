import Inverse.VaultReturnCeiling

/-! # The first child with bottom zero

Starting below a bottom-zero column, if all children have bottom
zero, a child at or above the current middle level inherits this
property. Increases in the subscript on such paths are successors.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

def Thin (M : Mat) (i : Nat) :=
  entry M 2 i = 0 ∧ ∀ k ∈ children M i, entry M 2 k = 0

theorem thin_of_first (hs : standard M) (hi : entry M 2 i = 0)
    (hz : entry M 2 (i+1) = 0) : Thin M i := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  refine ⟨hi,?_⟩
  intro k hk
  have hf := first_child hk
  have he := AQS.sib_colLe X.loc.1 hf hk (mem_children hk).1
  rw [entry_col M k,entry_col M (i+1)] at he
  simp only [colLe] at he
  have hp := (mem_children_iff.mp hk).2
  have hp' := (mem_children_iff.mp hf).2
  have := X.r0p _ _ hp
  have := X.r0p _ _ hp'
  have := X.r1s _ _ hp'
  by_contra hn
  have := J _ _ hn hp
  have := X.z2 k
  have hb : col M k = bump M i := by
    rw [col_eq_entries,bump,show entry M 0 k = entry M 0 i + 1 by omega,
      show entry M 1 k = entry M 1 i by omega,show entry M 2 k = 1 by omega]
  have := X.loc.2.2.1 _ _ hk hb
  omega

theorem Thin.descend (hs : standard M) (lev : Thin M i)
    (hk : k ∈ children M i) (eq : entry M 1 i ≤ entry M 1 k) : Thin M k := by
  have hz := lev.2 _ hk
  have hi := lev.1
  refine ⟨hz,?_⟩
  intro q hq
  obtain ⟨f,hf⟩ := Nat.exists_eq_add_of_le eq
  have X := (sInvXJ_std hs.1 hs.2).1
  have hki := X.r0p _ _ (mem_children_iff.mp hk).2
  have h₁ := first_child hq
  have h₂ := first_child hk
  have h₀ := X.r0p _ _ (mem_children_iff.mp h₁).2
  have h₀' := X.r0p _ _ (mem_children_iff.mp h₂).2
  have hik := (mem_children hk).1
  have hkm := (mem_children h₁).2
  let P := M.take (k+1+1)
  let A := (M.drop (i+1)).take (k-(i+1))
  have ha : M.take k = M.take i ++ col M i :: A := by
    have hh := List.take_add (l:=M) (i:=i+1) (j:=k-(i+1))
    rw [show i+1+(k-(i+1)) = k by omega,List.take_succ_eq_append_getElem (by omega : i < M.length),
      ← col_getElem' (by omega : i < M.length)] at hh
    simpa [A] using hh
  have hmat : P = (M.take i ++ (entry M 0 i,entry M 1 i,entry M 2 i) ::
      (A ++ (entry M 0 i+1,entry M 1 i+f,entry M 2 i) :: ([col M (k+1)] ++ []))) ++ [] := by
    unfold P
    rw [List.take_succ_eq_append_getElem hkm,← col_getElem' hkm,
      List.take_succ_eq_append_getElem (by omega : k < M.length),
      ← col_getElem' (by omega : k < M.length),ha,col_eq_entries M i,col_eq_entries M k,
      hki,hf,hz,hi]
    simp
  have hA : ∀ r ∈ A, entry M 0 i < r.1 := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp hr
    unfold A at hv ⊢
    rw [List.length_take] at hv
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : i+1+v < M.length)]
    exact anc0_interval (anc0_of_child hk) _ (by omega) (by omega)
  have core := T0H10Core.core_of_std (Sibling.take hs).1 (by rw [hmat];simp : P ≠ [])
  have h := core hmat (by omega) (.inr hi) hA
    (by intro r hr;rw [List.mem_singleton.mp hr,entry_col M (k+1)];simp only;omega)
    (by simp) (.inl rfl) (.inl rfl) (by
      intro U V x he hx _
      have := hA x (by rw [he];simp)
      omega)

  rw [List.append_nil] at h
  have hsuf : A ++ [(entry M 0 i+1,entry M 1 i+f,entry M 2 i),col M (k+1)] =
      (M.drop (i+1)).take (k+1-i) := by
    have hh := List.take_add (l:=M.drop (i+1)) (i:=k-(i+1)) (j:=2)
    rw [List.drop_drop,show i+1+(k-(i+1)) = k by omega,
      show k-(i+1)+2 = k+1-i by omega,List.drop_eq_getElem_cons (by omega : k < M.length),
      List.drop_eq_getElem_cons hkm,← col_getElem' hkm,← col_getElem' (by omega : k < M.length),
      col_eq_entries M k,hki,hf,hz] at hh
    simpa [A,hi] using hh.symm
  rw [hsuf] at h

  have hhead : ∃ R, (M.drop (i+1)).take (k+1-i) = col M (i+1) :: R := by
    rw [List.drop_eq_getElem_cons (by omega : i+1 < M.length),
      ← col_getElem' (by omega : i+1 < M.length),show k+1-i = (k-i)+1 by omega,List.take_succ_cons]
    exact ⟨_,rfl⟩
  obtain ⟨R,hr⟩ := hhead
  rw [hr,TRIO.hshift_cons,entry_col M (i+1),entry_col M (k+1)] at h
  have hsub : entry M 1 (i+1) ≤ entry M 1 i + 1 :=
    X.r1s _ _ (mem_children_iff.mp h₂).2
  have hbot := lev.2 _ h₂
  have bound : entry M 1 (k+1) < entry M 1 k + 1 ∨
      (entry M 1 (k+1) = entry M 1 k + 1 ∧ entry M 2 (k+1) = 0) := by
    split at h <;> have he := TRIO.sle_cons_cons.mp h <;>
      simp only [TRIO.collt,Prod.mk.injEq] at he <;> omega
  have hle := child_mid hs h₁ hq (mem_children hq).1
  by_cases hlt : entry M 1 (k+1) ≤ entry M 1 k
  · have hlev : Level M k := ⟨hz,fun _ hq =>
      (child_mid hs h₁ hq (mem_children hq).1).trans hlt⟩
    exact hlev.child_zero hs hq
  exact (thin_of_first hs hz (by omega)).2 q hq

theorem raised_one (H : Data M p) (h : Ready M (valuation M) rk i)
    (hc : k ∈ children M d) (hr : rk false d < rk true i)
    (hz : entry M 2 k = 0) (hl : entry M 1 d < entry M 1 k) :
    (valuation M).v k = add ((valuation M).v d) one := by
  have hp := (mem_children_iff.mp hc).2
  have hpm := par1_of_child hp hl
  have hk := (mem_children hc).2
  have hn : upg M k = none := by
    cases hu : upg M k with
    | none => rfl
    | some a =>
      obtain ⟨m,hm,hk',_,he'|⟨ha,hak⟩⟩ := upg_facts hu
      · exact (hl.not_ge (forward H.std hc (by rwa [← he'])).1).elim
      rw [hpm] at hm;cases hm
      have := (anc0_par ha hak.ne hp).le
      have := par_lt _ _ _ _ hk'
      omega
  rw [(h.cons _ hk).2,vRhs,if_neg (by omega : entry M 1 k ≠ 0),if_pos hz,hpm,hn]
  exact sf_ot (isOT_add (h.sub d ((mem_children hc).1.trans hk) hr) isOT_one)

theorem Thin.same_sub (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (lev : Thin M d) (hl : entry M 1 k = entry M 1 d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i) :
    (valuation M).v k ≤ (valuation M).v d := by
  have hg := le1_self ((mem_children hc).1.trans (mem_children hc).2)
  have h₂ := lev.2 _ hc
  have hmd := middle_ancestor hg
  have hm := (guard_rank h.rank hg).trans_lt ((h.rank d hg.2.1).1.trans hrq)
  have above (g) (ha : Anc0 M g k) (hne : g ≠ k) (he : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g d := earlier_of_guard hg
        (anc0_par ha hne (mem_children_iff.mp hc).2) (he.trans_eq hl)
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hmk := hmd.trans (anc0_of_child hc)
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt (valuation M) (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      have ha' := above b ha.above ha.earlier.ne hb'.le
      have nh : ¬ (d ∈ children M b ∧ col M d = bump M b) := by
        intro nh
        have := e2_of_col nh.2
        have := lev.1
        omega
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have eq := ha.eq.symm.trans ha.shape
      have := e1_of_col eq
      have := e2_of_col eq
      have := X.z2 (k+1)
      have := par1_entry_lt ha.par
      have := ha.earlier
      have nn : Neighbors M u b (k+1) :=
        ⟨ha.left,ha.right,by omega,ha.next,ha.eq,by omega,by omega⟩
      have small := (((h.rank k hk).2.2 hz).2.1 h₂ _ hu).trans hrk
      have := H.len
      have hg := (grow H h hh (by omega : b < p)).2 (oldrank.trans_lt hm)
      rw [upgraded h hk hr hz h₂ hu]
      exact ((ih nn small).trans hg).trans (spine'.2 hm)
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk d
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm






theorem Thin.bound (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (lev : Thin M d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i) :
    (valuation M).v k ≤ add ((valuation M).v d) one := by
  have hi := (mem_children hc).1.trans (mem_children hc).2
  rcases lt_trichotomy (entry M 1 k) (entry M 1 d) with hl|he|hr
  · exact (child_below_parent H h hh ih hc hrk hrq hl).le.trans (lt_add_principal z z _).le
  · exact (lev.same_sub H h hh ih he hc hrk hrq).trans (lt_add_principal z z _).le
  exact (raised_one H h hc ((h.rank d hi).1.trans hrq) (lev.2 _ hc) hr).le

#print axioms Thin.descend
#print axioms Thin.bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
