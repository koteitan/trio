import Inverse.SuccTail

/-! # Starting the diagonal inside a partial copy -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)


theorem tip_seed (hx : Rest x (readTerm X.1)) (n : Nat) :
    SeedOK z (height (readTerm X.1) (n+1)) (readTerm X.1) (Om x) := by
  let a := readTerm X.1
  have hl : x < succ a := hx.le.trans_lt (lt_succ_self _)
  have hu : Om (succ a) < fs (height a (n+1)) (Om x) := by
    rw [pass,tower]
    have hpos : z < tower (succ a) (Om x) n := by cases n <;> exact z_lt_psi _ _ _
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hpos⟩)
  have hh : ∀ g ∈ comps z (Om x), g < fs (height a (n+1)) (Om x) := by
    intro g hg
    simp [Om,comps,lt_z_false] at hg
    rcases hg with rfl|hg
    · exact (z_lt_psi _ _ _).trans hu
    have he : x < E0 := hx.le.trans_lt ((read_lt _ _).mpr X.2.2)
    exact (comps_z_lt_of_lt_E0 hx.ot he _ hg).trans (he.trans ((by decide : E0 < Om one).trans
      ((le_psi_sub (one_le_of_ne_z ((z_le _).trans_lt (lt_succ_self a)).ne')).trans_lt hu)))
  refine ⟨isOT_om.mpr hx.ot,psi_lt_psi_z_iff.mpr (.inl hl),?_,hh,?_⟩
  · rcases hx.le.eq_or_lt with h|h
    · rw [h];exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans (h ▸ hu)⟩)
    exact psi_lt_psi_z_iff.mpr (.inl h)
  intro u c t hc _ h g hg
  exact ⟨c,List.mem_append_left _ (by simp [comps,h]),
    ((hh g (comps_mono (z_le _) hg)).trans hc).le⟩

theorem height_strict (a : T) : StrictMono (height a) :=
  strictMono_nat_of_lt_succ fun _ => tower_lt _ _

theorem short_seed (hi : i ≤ n) :
    SeedOK z (height (readTerm X.1) (n+1)) (readTerm X.1)
      (psi (readTerm X.1) (height (readTerm X.1) i) z) := by
  have hs : Ramp.Soft (height (readTerm X.1) i) (height (readTerm X.1) (n+1)) :=
    ⟨height_strict _ (by omega), fun _ _ _ _ _ hg =>
      .inl (comps_lt (value_ot X i) _ (comps_mono (z_le _) hg)).le⟩
  have ho := value_ot X i
  have he : isOT (psi (readTerm X.1) (height (readTerm X.1) i) z) = true :=
    isOT_psi_iff.mpr ⟨(read_ot _).mpr X.2.1,isOT_arg ho,rfl,z_le _,fun _ h =>
      comps_lt ho _ (comps_mono (z_le _) h)⟩
  apply hs.seed (value_ot X _) (big _ _) (z_le _) he
  rw [pass]
  exact ((height_strict _).monotone hi).trans (tower_rise (z_lt_psi _ _ _) _).le


def Partial (a : T) (n : Nat) (y : T) := z < y ∧
  ∃ x j, SeedOK z (height a (n+1)) a x ∧ y = gamS a (height a (n+1)) x j

theorem Partial.up (h : Partial a n y) :
    Partial a n (psi a (tower (succ a) y (n+1)) z) := by
  obtain ⟨_,x,j,hs,rfl⟩ := h
  exact ⟨z_lt_psi _ _ _,x,j+1,hs,by rw [gamS,pass]⟩

theorem partial_gap (h : Partial (readTerm X.1) n y) :
    Gap (succ (readTerm X.1)) (tower (succ (readTerm X.1)) y n) := by
  obtain ⟨hp,x,j,hs,rfl⟩ := h
  have ho := isOT_diag_seed (value_ot X _) (big _ _) (by simp [lt_z_false]) hs j
  rw [pass] at ho
  refine ⟨ho,?_⟩
  cases n with
  | zero => exact hp
  | succ n => exact z_lt_psi _ _ _

theorem gamma_strict (a : T) (n : Nat) : StrictMono (gamma a n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  induction j with
  | zero =>
    rw [gamma_next]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (positive a n 0) (n+1)⟩)
  | succ j ih =>
    rw [gamma_next,gamma_next]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih _⟩)

theorem take_cell (hi : i ≤ n) : (cell d r n).take (i+2) = cell d r i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => exact List.take_of_length_le (by simp)
  | succ k ih =>
    rw [show cell d r (i+(k+1)) = cell d r (i+k) ++ [(d+1+(i+k+1),r+1,0)] by
        rw [cell,cell,← Nat.add_assoc i k 1,rail_append,List.append_assoc],
      List.take_append_of_le_length (by simp),ih (by omega)]

theorem part_cell (hx : Rest x (readTerm X.1))
    (hi : 0 < i) (hl : i ≤ (cell d r n).length) :
    ∃ y, Tail ((cell d r n).take i) d r (readTerm X.1) x y ∧ Partial (readTerm X.1) n y ∧
      y ≤ gamma (readTerm X.1) n 0 ∧
      (i < (cell d r n).length → y < gamma (readTerm X.1) n 0) := by
  match i with
  | 0 => omega
  | 1 =>
    have hh : Om x < gamma (readTerm X.1) n 0 := by
      rcases hx.le.eq_or_lt with he|he
      · rw [he];exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)
      exact psi_lt_psi_z_iff.mpr (.inl he)
    exact ⟨_,Tail.tip _ _ _ _,⟨z_lt_psi _ _ _,Om x,0,tip_seed X hx n,rfl⟩,hh.le,fun _ => hh⟩
  | i+2 =>
    rw [cell_len] at hl
    have ht : i ≤ n := by omega
    rw [take_cell ht,cell_len]
    refine ⟨_,Tail.last _ _ _ _ _,⟨z_lt_psi _ _ _,_,0,short_seed X ht,rfl⟩,?_,?_⟩
    · rcases ht.eq_or_lt with he|he
      · subst i;exact le_rfl
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,height_strict _ he⟩)).le
    intro hh
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,height_strict _ (by omega : i < n)⟩)


theorem portion (hx : Rest x (readTerm X.1))
    (hi : 0 < i) (hl : i ≤ (train d r n (j+1)).length) :
    ∃ y, Tail ((train d r n (j+1)).take i) d r (readTerm X.1) x y ∧ Partial (readTerm X.1) n y ∧
      y ≤ gamma (readTerm X.1) n j ∧
      (i < (train d r n (j+1)).length → y < gamma (readTerm X.1) n j) := by
  induction j generalizing d i with
  | zero =>
    rw [train_next,show train _ _ _ 0 = [] from rfl,List.append_nil] at hl ⊢
    exact part_cell X hx hi hl
  | succ j ih =>
    rw [train_next,List.length_append] at hl
    rw [train_next,List.length_append]
    by_cases h : i ≤ (cell d r n).length
    · rw [List.take_append_of_le_length h]
      obtain ⟨y,ht,hp,hs,_⟩ := part_cell X hx hi h
      have hu := hs.trans_lt (gamma_strict _ _ (Nat.succ_pos j))
      exact ⟨y,ht,hp,hu.le,fun _ => hu⟩
    obtain ⟨y,ht,hp,hs,hh⟩ := ih (d := d+(n+2)) (i := i-(cell d r n).length)
      (by omega) (by omega)
    rw [List.take_append,List.take_of_length_le (by omega),gamma_next]
    refine ⟨_,ht.prepend,hp.up,?_,fun hlt => ?_⟩
    · rcases hs.eq_or_lt with he|he
      · rw [he];exact le_rfl
      exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise he _⟩)).le
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (hh (by omega)) _⟩)

#print axioms portion
end Ytosk.Inverse.Index.SuccTower
