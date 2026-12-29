import Inverse.VaultReturnLive

/-! # Comparison of raised returns by the heartwood shift -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure Heart (M : Mat) (i k r : Nat) : Prop where
  guard : TRIO.le1 M i k
  mid : entry M 1 i + r = entry M 1 k
  zero : entry M 2 i = 0
  bottom : entry M 2 k = 0
  before : i < k

theorem HighReturn.heart (hs : standard M) (v : HighReturn M rk y a)
    (hz : entry M 2 y = 0) : Heart M y a 1 := by
  have hl := (mem_children v.first).1.trans (mem_children v.first).2
  have lt := par_lt _ _ _ _ v.parent
  have X := (sInvXJ_std hs.1 hs.2).1
  exact ⟨le1_par1_up (le1_self (lt.trans hl)) v.parent hl,
    by have := T0H10Core.par1_row_eq_succ X.r1s v.parent;omega,hz,v.bottom,lt⟩

namespace Heart
variable (f : Heart M i k r)
include f

theorem path : Anc0 M i k := row_one f.guard

theorem spine_ok (hik : i < k) (hk : k < M.length) :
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
  have rise := (le1_window hk f.path).mp f.guard a (anc_between f.path a hia.le hak.le) ha hia.ne'
  have h₁ : entry M 1 a = col'.2.1 := congrArg (fun x => x.2.1) hc
  omega


theorem core_prefix (hs : standard M) (hik : i < k)
    (hk : k+t < M.length) (hm : entry M 1 i + r = entry M 1 k)
    (hb : entry M 2 i = entry M 2 k)
    (deep : ∀ r, k < r → r ≤ k+t → entry M 0 k < entry M 0 r) :
    TRIO.sle ((M.drop (k+1)).take t) (TRIO.hshift (entry M 1 i) (entry M 0 k - entry M 0 i) r
      ((M.drop (i+1)).take (k+t-i))) := by
  let e := entry M 0 k - entry M 0 i
  let A := (M.drop (i+1)).take (k-(i+1))
  let B := (M.drop (k+1)).take t
  let P := M.take (k+t+1)
  have hdep := anc0_e0_lt f.path hik.ne
  have he : entry M 0 i + e = entry M 0 k := by unfold e;omega
  have hcol : col M k = (entry M 0 i+e,entry M 1 i+r,entry M 2 i) := by
    rw [col_eq_entries,he,hm,hb]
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
      (A ++ (entry M 0 i+e,entry M 1 i+r,entry M 2 i) :: (B ++ []))) ++ [] := by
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
  have H := core hmat (by omega) (.inr f.zero) hA hB (by simp) (.inl rfl) (.inl rfl)
    (by rw [he];exact f.spine_ok hik (by omega))
  rw [List.append_nil] at H
  rw [hAB,hcol]
  exact H


end Heart

#print axioms Heart.core_prefix
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
