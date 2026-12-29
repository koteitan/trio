import Inverse.VaultReturnBump

/-! # Paths without an increase in the middle row

For a child at its parent's level the core theorem bounds its first
child by the shift of the parent's first child. Thus absence of any
rise persists when we follow a child at the same level.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

def Level (M : Mat) (i : Nat) :=
  entry M 2 i = 0 ∧ ∀ k ∈ children M i, entry M 1 k ≤ entry M 1 i

theorem Level.child_zero (hs : standard M) (lev : Level M i) (hk : k ∈ children M i) :
    entry M 2 k = 0 := by
  have ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  by_contra hn
  have hp := (mem_children_iff.mp hk).2
  have he := (J k i hn hp).antisymm (lev.2 k hk)
  have hb : col M k = bump M i := by
    rw [col_eq_entries,bump,X.r0p _ _ hp,he]
    have := X.z2 k
    rw [show entry M 2 k = 1 by omega]
  have := X.loc.2.2.1 _ _ hk hb
  have := lev.1
  omega

theorem child_mid (hs : standard M) (ha : a ∈ children M i)
    (hb : b ∈ children M i) (hle : a ≤ b) : entry M 1 b ≤ entry M 1 a := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have he := AQS.sib_colLe X.loc.1 ha hb hle
  rw [entry_col M a,entry_col M b] at he
  have := X.r0p _ _ (mem_children_iff.mp ha).2
  have := X.r0p _ _ (mem_children_iff.mp hb).2
  simp only [colLe] at he
  omega

theorem Level.descend (hs : standard M) (lev : Level M i)
    (hk : k ∈ children M i) (eq : entry M 1 k = entry M 1 i) : Level M k := by
  have hz := lev.child_zero hs hk
  refine ⟨hz,?_⟩
  intro q hq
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
      (A ++ (entry M 0 i+1,entry M 1 i+0,entry M 2 i) :: ([col M (k+1)] ++ []))) ++ [] := by
    unfold P
    rw [List.take_succ_eq_append_getElem hkm,← col_getElem' hkm,
      List.take_succ_eq_append_getElem (by omega : k < M.length),
      ← col_getElem' (by omega : k < M.length),ha,col_eq_entries M i,col_eq_entries M k,
      hki,eq,hz,lev.1]
    simp
  have hA : ∀ r ∈ A, entry M 0 i < r.1 := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp hr
    unfold A at hv ⊢
    rw [List.length_take] at hv
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : i+1+v < M.length)]
    exact anc0_interval (anc0_of_child hk) _ (by omega) (by omega)
  have core := T0H10Core.core_of_std (Sibling.take hs).1 (by rw [hmat];simp : P ≠ [])
  have h := core hmat (by omega) (.inl rfl) hA
    (by intro r hr;rw [List.mem_singleton.mp hr,entry_col M (k+1)];simp only;omega)
    (by simp) (.inl rfl) (.inl rfl) (by
      intro U V x he hx _
      have := hA x (by rw [he];simp)
      omega)
  rw [TRIO.hshift_f0,List.append_nil] at h
  have hsuf : A ++ [(entry M 0 i+1,entry M 1 i+0,entry M 2 i),col M (k+1)] =
      (M.drop (i+1)).take (k+1-i) := by
    have hh := List.take_add (l:=M.drop (i+1)) (i:=k-(i+1)) (j:=2)
    rw [List.drop_drop,show i+1+(k-(i+1)) = k by omega,
      show k-(i+1)+2 = k+1-i by omega,List.drop_eq_getElem_cons (by omega : k < M.length),
      List.drop_eq_getElem_cons hkm,← col_getElem' hkm,← col_getElem' (by omega : k < M.length),
      col_eq_entries M k,hki,eq,hz] at hh
    simpa [A,lev.1] using hh.symm
  rw [hsuf] at h
  have hl := sle_at (t:=0) h (by simp) (by
    simp only [TRIO.shiftr01,List.length_map,List.length_take,List.length_drop];omega)
    (fun a ha => by omega)
  have hh := child_mid hs h₁ hq (mem_children hq).1
  have := lev.2 _ h₂
  have e : col (TRIO.shiftr01 1 0 ((M.drop (i+1)).take (k+1-i))) 0 =
      (entry M 0 (i+1)+1,entry M 1 (i+1)+0,entry M 2 (i+1)) := by
    rw [col_getElem' (by simp only [TRIO.shiftr01,List.length_map,List.length_take,List.length_drop];omega)]
    simp only [TRIO.shiftr01,List.getElem_map,List.getElem_take,List.getElem_drop,Nat.add_zero,
      ← col_getElem' (by omega : i+1 < M.length)]
    rfl
  rw [e,show col [col M (k+1)] 0 = col M (k+1) by rfl,entry_col M (k+1)] at hl
  simp only [TRIO.collt,Prod.mk.injEq] at hl
  omega

theorem Level.sub (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (lev : Level M d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i) :
    (valuation M).v k ≤ (valuation M).v d := by
  have hg := le1_self ((mem_children hc).1.trans (mem_children hc).2)
  have hl := lev.2 _ hc
  have h₂ := lev.child_zero H.std hc
  have hmd := middle_ancestor hg
  have hm := (guard_rank h.rank hg).trans_lt ((h.rank d hg.2.1).1.trans hrq)
  have above (g) (ha : Anc0 M g k) (hne : g ≠ k) (he : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g d := earlier_of_guard hg
        (anc0_par ha hne (mem_children_iff.mp hc).2) (he.trans hl)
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




#print axioms Level.descend
#print axioms Level.sub
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
