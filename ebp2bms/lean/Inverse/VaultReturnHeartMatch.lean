import Inverse.VaultReturnHeartCore

/-! # First differing column of a raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Classical

noncomputable def heartCol (M : Mat) (i k r u : Nat) :=
  (entry M 0 (i+u) + (entry M 0 k - entry M 0 i),
   entry M 1 (i+u) + (if TRIO.le1 M i (i+u) then r else 0),
   entry M 2 (i+u))

def HeartMatch (M : Mat) (i k r t : Nat) :=
  ∀ u, u < t → col M (k+u) = heartCol M i k r u

theorem HeartMatch.depth (h : HeartMatch M i k r t) (hu : u < t) :
    entry M 0 (k+u) = entry M 0 (i+u) + (entry M 0 k - entry M 0 i) :=
  e0_of_col (h _ hu)

theorem heart_slice (hl : i+t < M.length)
    (hd : ∀ x, i < x → x ≤ i+t → entry M 0 i < entry M 0 x) (k r : Nat) :
    TRIO.hshift (entry M 1 i) (entry M 0 k - entry M 0 i) r ((M.drop (i+1)).take t) =
      (List.range' 1 t).map (heartCol M i k r) := by
  have h := TRIO.hshift_gseg (M:=M) (r:=i) (e:=entry M 0 k - entry M 0 i) (f:=r)
    t (a:=i+1) (pa:=i) (le1_self (by omega)) (by omega) (by omega)
    (fun j h h' => hd j h (by omega)) (by intro j h h';omega)
  have e : (M.drop (i+1)).take t =
      (List.range' (i+1) t).map (fun j => (entry M 0 j,entry M 1 j,entry M 2 j)) := by
    apply List.ext_getElem
    · simp;omega
    intro u hu hu'
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,List.getElem_take,List.getElem_drop]
    rw [← col_getElem' (by simp at hu';omega : i+1+u < M.length),col_eq_entries]
  rw [e]
  refine h.symm.trans ?_
  apply List.ext_getElem
  · simp
  intro u hu hu'
  simp only [List.getElem_map,List.getElem_range',Nat.one_mul,heartCol,Nat.add_assoc]
  rfl

structure HeartGap (M : Mat) (i k r t : Nat) : Prop where
  pos : 0 < t
  size : k+t < M.length
  same : HeartMatch M i k r t
  drop : TRIO.collt (col M (k+t)) (heartCol M i k r t)

namespace Heart
variable (f : Heart M i k r)
include f

theorem deep_left (hik : i < k) (he : HeartMatch M i k r t) :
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
    have := he.depth (by omega : r < t)
    omega

theorem raw_return (hs : standard M) (hik : i < k)
    (ht : 0 < t) (hl : k+t < M.length) (he : HeartMatch M i k r t) :
    TRIO.collt (col M (k+t)) (heartCol M i k r t) ∨
      col M (k+t) = heartCol M i k r t := by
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
    have := he.depth (by omega : a < t)
    omega
  have h := core_prefix f hs hik hl f.mid (f.zero.trans f.bottom.symm) deep
  have all (x) (hx : i < x) (hx' : x ≤ i+(k+t-i)) : entry M 0 i < entry M 0 x := by
    by_cases h : x ≤ k
    · exact anc0_interval f.path _ hx h
    exact hd.trans (deep x (by omega) (by omega))
  rw [heart_slice (by omega : i+(k+t-i) < M.length) all] at h
  let L := (M.drop (k+1)).take t
  let R := (List.range' 1 (k+t-i)).map (heartCol M i k r)
  have lenL : t ≤ L.length := by simp [L];omega
  have lenR : t ≤ R.length := by simp [R];omega
  have left (u) (hu : u < t) : col L u = col M (k+(u+1)) := by
    rw [col_getElem' (hu.trans_le lenL)]
    unfold L
    rw [List.getElem_take,List.getElem_drop,← col_getElem' (by omega : k+1+u < M.length),
      show k+1+u = k+(u+1) by omega]
  have right (u) (hu : u < t) : col R u = heartCol M i k r (u+1) := by
    rw [col_getElem' (hu.trans_le lenR)]
    unfold R
    rw [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.add_comm 1 u]
  have heq (a) (ha : a < t-1) : col L a = col R a := by
    rw [left _ (by omega),right _ (by omega),he _ (by omega)]
  have hh := sle_at h (by omega : t-1 < L.length) (by omega : t-1 < R.length) heq
  rwa [left _ (by omega),right _ (by omega),show t-1+1 = t by omega] at hh

theorem compare (hs : standard M) :
    HeartMatch M i k r (M.length-k) ∨ ∃ t, HeartGap M i k r t := by
  have hik := f.before
  have hd := anc0_e0_lt f.path hik.ne
  by_cases h : HeartMatch M i k r (M.length-k)
  · exact .inl h
  right
  unfold HeartMatch at h
  push Not at h
  let t := Nat.find h
  have spec : t < M.length-k ∧ col M (k+t) ≠ heartCol M i k r t := Nat.find_spec h
  have ht : 0 < t := by
    by_contra! he
    apply spec.2
    rw [show t = 0 by omega,col_eq_entries,heartCol,Nat.add_zero,Nat.add_zero,
      if_pos (le1_self f.guard.1),f.mid,f.zero,f.bottom]
    simp only [Prod.mk.injEq]
    exact ⟨by omega,trivial⟩
  have same : HeartMatch M i k r t := by
    intro u hu
    by_contra ne
    exact Nat.find_min h hu ⟨by omega,ne⟩
  have size : k+t < M.length := by have := spec.1;omega
  exact ⟨t,ht,size,same,
    (raw_return f hs hik ht size same).resolve_right spec.2⟩

end Heart

#print axioms Heart.compare
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
