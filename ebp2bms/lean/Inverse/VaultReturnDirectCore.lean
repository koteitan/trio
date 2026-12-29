import Inverse.VaultReturnCross

/-! # Immediate returns to the same middle level

The intermediate columns in the linear list are deeper than the
parent. None of them can lie on the ancestor chain between the two
roots, so the spine condition in ArgDomCore is vacuous here.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Immediate (M : Mat) (i k : Nat) : Prop where
  child : k ∈ children M i
  mid : entry M 1 i = entry M 1 k
  zero : entry M 2 i = 0
  bottom : entry M 2 k = 0

namespace Immediate
variable (f : Immediate M i k)
include f

theorem path : Anc0 M i k := anc0_of_child f.child

theorem weak (hx : Anc0 M k x) (hp : par M 1 x = some y) (hy : y < k) : y < i := by
  have ha := anc0_of_par M 1 y x hp
  have hl := anc0_lt_len ha (par_lt _ _ _ _ hp).ne
  have hle := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hl)) hp hl
  have hyk := earlier_path hx ha hy.le
  have hyi := anc0_par hyk hy.ne (mem_children_iff.mp f.child).2
  exact lt_of_le_of_ne hyi.le (fun e => by
    subst y
    exact ((le1_window hl ha).mp hle k hyk hx hy.ne').ne f.mid)

theorem upgrade (hx : Anc0 M k x) (hu : upg M x = some y) (hy : y < k) : y < i := by
  obtain ⟨_,_,_,_,e|⟨ha,_⟩⟩ := upg_facts hu
  · have := hx.le;omega
  have hyi := anc0_par (earlier_path hx ha hy.le) hy.ne (mem_children_iff.mp f.child).2
  exact lt_of_le_of_ne hyi.le (fun e => upg_ne_e2z hu (e.symm ▸ f.zero))

theorem spine_ok (hs : standard M) :
    TRIO.SpineOK ((M.drop (i+1)).take (k-(i+1))) (entry M 0 k) (entry M 1 i+1) := by
  intro U V c eq lt _
  have hm : c ∈ (M.drop (i+1)).take (k-(i+1)) := by simp [eq]
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hm
  rw [List.length_take,List.length_drop] at ha
  rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : i+1+a < M.length)] at lt
  have := anc0_interval f.path (i+1+a) (by omega) (by omega)
  have h := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp f.child).2
  change entry M 0 (i+1+a) < entry M 0 k at lt
  omega

theorem core_prefix (hs : standard M) (hik : i < k)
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
    (by rw [he];exact f.spine_ok hs)
  rw [TRIO.hshift_f0,List.append_nil] at H
  rw [hAB,hcol]
  exact H

theorem deep_left (hik : i < k) (he : Aligned M i k t) :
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

theorem raw_return (hs : standard M) (hik : i < k)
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
  have h := core_prefix f hs hik hl (he 0 ht).2.1 (he 0 ht).2.2 deep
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

theorem compare (hs : standard M) : Aligned M i k (M.length-k) ∨ ∃ t, ReturnGap M i k t := by
  classical
  have hm := f.mid
  have hi := f.zero
  have hk := f.bottom
  obtain ⟨hik,hsize⟩ := mem_children f.child
  have hd := anc0_e0_lt f.path hik.ne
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
    (raw_return f hs hik ht (by omega) same).resolve_right spec.2⟩

end Immediate

#print axioms Immediate.compare
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
