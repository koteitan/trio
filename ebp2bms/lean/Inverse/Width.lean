import Inverse.WeakRoot
import Inverse.Common

/-! # A size measure that only counts nesting through subscripts -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}

/-- Subscript depth of the summands. The arguments are ignored. -/
def depth : T → Nat
  | z => 0
  | psi s _ c => max (depth s + 1) (depth c)

theorem lt_tower (h : depth x ≤ n) : x < tw one n := by
  induction n generalizing x with
  | zero => cases x <;> simp [depth,tw,one] at *
  | succ n ih =>
    cases x with
    | z => exact z_lt_psi _ _ _
    | psi s b c =>
      simp only [depth,max_le_iff,Nat.add_le_add_iff_right] at h
      exact psi_lt_psi.mpr (.inl (ih h.1))

theorem plus (hx : depth x ≤ n) (hy : depth y ≤ n) : depth (add x y) ≤ n := by
  induction x with
  | z => exact hy
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [add]; split
      · exact hy
      · exact max_le (le_trans (le_max_left _ _) hx) (ih (le_trans (le_max_right _ _) hx))

theorem tail (hx : depth x ≤ n) : depth (sub x y) ≤ n := by
  induction x generalizing y with
  | z => exact hx
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi => rw [sub]; split
             · exact hx
             · exact ih (le_trans (le_max_right _ _) hx)

theorem power (hn : 1 ≤ n) (hx : depth x ≤ n) : depth (omega x) ≤ n := by
  unfold omega
  split
  · exact hn
  split
  · exact hn
  · simp only [depth,max_le_iff] at *
    exact ⟨hx.1,Nat.zero_le _⟩

theorem final (hx : depth x ≤ n) : depth (last x) ≤ n := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    cases c with
    | z => exact hx
    | psi => exact ih (le_trans (le_max_right _ _) hx)

theorem norm (hx : depth x ≤ n) : depth (sf x) ≤ n := by
  induction x generalizing n with
  | z => exact hx
  | psi a b c ia _ ic =>
    simp only [depth,max_le_iff] at hx
    rw [sf,sp_eq_spArg]
    exact plus (max_le (Nat.succ_le_of_lt (lt_of_le_of_lt (ia le_rfl) hx.1)) (Nat.zero_le _)) (ic hx.2)

theorem sum {l : List T} (h : ∀ x ∈ l, depth x ≤ n) : depth (sumN l) ≤ n := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact norm (plus (ih fun y hy => h y (by simp [hy])) (h x (by simp)))

/-- The same bound imposed everywhere in the syntax, including arguments. -/
def Short (n : Nat) : T → Prop
  | z => True
  | psi s b c => depth s < n ∧ Short n s ∧ Short n b ∧ Short n c

theorem empty : Short n z := trivial

theorem Short.le (hx : Short n x) : depth x ≤ n := by
  induction x with
  | z => exact Nat.zero_le _
  | psi a b c _ _ ih =>
    rw [Short] at hx
    exact max_le hx.1 (ih hx.2.2.2)


theorem Short.plus (hx : Short n x) (hy : Short n y) : Short n (add x y) := by
  induction x with
  | z => exact hy
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Short] at hx
      rw [add]; split
      · exact hy
      · rw [Short]; exact ⟨hx.1,hx.2.1,hx.2.2.1,ih hx.2.2.2⟩

theorem Short.tail (hx : Short n x) : Short n (sub x y) := by
  induction x generalizing y with
  | z => exact hx
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Short] at hx
      rw [sub]; split
      · exact hx
      · exact ih hx.2.2.2

theorem Short.cut (hx : Short n x) : Short n (Ytosk.cut y x) := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    rw [Short] at hx
    rw [Ytosk.cut]; split
    · exact empty
    · rw [Short]; exact ⟨hx.1,hx.2.1,hx.2.2.1,ih hx.2.2.2⟩

theorem Short.split (hx : Short n x) : Short n (Ytosk.split x y).1 := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    rw [Short] at hx
    rw [Ytosk.split]; split
    · exact empty
    · dsimp only; rw [Short]; exact ⟨hx.1,hx.2.1,hx.2.2.1,ih hx.2.2.2⟩

theorem Short.final (hx : Short n x) : Short n (last x) := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    rw [Short] at hx
    cases c with
    | z => exact hx
    | psi => exact ih hx.2.2.2

theorem Short.power (hx : Short n x) (hn : 1 ≤ n) : Short n (omega x) := by
  unfold omega
  split
  · rw [Short]; exact ⟨hn,empty,hx,empty⟩
  split
  · exact ⟨hn,empty,empty,empty⟩
  · rw [Short] at hx ⊢
    exact ⟨hx.1,hx.2.1,hx.2.2.1.split.plus (Short.tail hx),empty⟩

theorem Short.sp (ha : Short n a) (hd : depth a < n) (hb : Short n b) (hx : Short n x) :
    Short n (Ytosk.sp a b x) := by
  induction x generalizing b with
  | z => exact ⟨hd,ha,hb,empty⟩
  | psi s y c _ _ ih =>
    rw [Short] at hx
    have ht : Short n (psi s y z) := ⟨hx.1,hx.2.1,hx.2.2.1,empty⟩
    rw [Ytosk.sp]; split
    · exact ih (hx.2.2.1.cut.plus ht.tail) hx.2.2.2
    · exact ih (hb.plus ht) hx.2.2.2

theorem Short.norm (hx : Short n x) : Short n (sf x) := by
  induction x with
  | z => exact hx
  | psi a b c ia ib ic =>
    rw [Short] at hx
    rw [sf]
    exact ((ia hx.2.1).sp (lt_of_le_of_lt (Width.norm le_rfl) hx.1) empty
      (ib hx.2.2.1)).plus (ic hx.2.2.2)

theorem Short.sum {l : List T} (h : ∀ x ∈ l, Short n x) : Short n (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => exact empty
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact ((ih fun y hy => h y (by simp [hy])).plus (h x (by simp))).norm


theorem deep {rk : Bool → Nat → Nat} (h : Cons M ρ) (hr : Rk M rk)
    (hn : 1 ≤ n) (hv : ∀ i, i < M.length → depth (ρ.v i) < n) :
    Short n (root M ρ) := by
  have aux : ∀ m i, i < M.length →
      (rk false i ≤ m → Short n (ρ.v i)) ∧ (rk true i ≤ m → Short n (ρ.o i)) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro i hi
      obtain ⟨ho,hc,hb⟩ := hr i hi
      constructor
      · intro hm
        rw [(h i hi).2,vRhs]
        split
        · exact empty
        rename_i h1
        obtain ⟨hp,hu,hb'⟩ := hb h1
        have he : Short n (vOpt ρ (par M 1 i)) := by
          cases ep : par M 1 i with
          | none => exact empty
          | some j =>
            exact (ih _ (lt_of_lt_of_le (hp _ ep) hm) j ((par_lt M 1 i j ep).trans hi)).1 le_rfl
        split
        · rename_i h2
          apply Short.norm
          apply he.plus
          cases eu : upg M i with
          | none => exact ⟨hn,empty,empty,empty⟩
          | some j =>
            exact ((ih _ (lt_of_lt_of_le (hu h2 _ eu) hm) j (upg_lt hi eu)).1 le_rfl).final
        · rename_i h2
          apply Short.norm
          apply he.plus
          refine Short.power (Short.sum ?_) hn
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨hn,empty,empty,empty⟩
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
          rw [bumpTerm]; split
          · rename_i hj'
            refine Short.power (Short.sum ?_) hn
            intro x hx
            obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
            exact (ih _ (lt_of_lt_of_le (hb' h2 j hj hj' k hk) hm) k (mem_children hk).2).2 le_rfl
          · exact empty
      · intro hm
        rw [(h i hi).1,oRhs]
        refine Short.norm ⟨hv i hi,(ih _ (ho.trans_le hm) i hi).1 le_rfl,Short.sum ?_,empty⟩
        intro x hx
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        rw [cnt]; split
        · exact empty
        rename_i hj'
        split
        · exact empty
        rename_i hu
        exact (ih _ ((hc j hj hj' hu).trans_le hm) j (mem_children hj).2).2 le_rfl
  apply Short.sum
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  split
  · exact (aux _ i (List.mem_range.mp hi)).2 le_rfl
  · exact empty

end Ytosk.Inverse.Width

#print axioms Ytosk.Inverse.Width.norm
#print axioms Ytosk.Inverse.Width.deep
