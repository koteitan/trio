import Inverse.WidthEdge

/-! # Removing a fixed prefix in a family of dependency graphs -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}

/-- Allow the reads before r to be replaced by constants. -/
def Tail (M : Mat) (r w : Nat) : Prop :=
  ∀ f, Reads M r f → (∀ i, i < r → f i ≤ 1) → ∀ i, i < M.length → f i ≤ w

variable {w : Nat}

theorem Tail.clip (h : Tail M r w) (hs : SInv M) (hr : Rk M rk)
    (hf : Reads M 0 f) (a : Nat) (hb : ∀ i, i < r → i < M.length → rk false i < a → f i ≤ b) :
    ∀ i, i < M.length → rk false i < a → f i ≤ b + w := by
  let g := fun i => if i < M.length ∧ rk false i < a then f i - b else 0
  have hg : Reads M r g := by
    intro i _ hi hi'
    have he : rk false i < a := by
      by_contra ht
      simp [g,ht] at hi'
    rw [show g i = f i - b by simp [g,hi,he]] at hi' ⊢
    obtain ⟨j,d,hj,hj'⟩ := hf i (Nat.zero_le _) hi (by omega)
    refine ⟨j,d,hj,?_⟩
    rw [show g j = f j - b by simp [g,hj.valid hi,(hj.down hs hr hi).trans he]]
    omega
  have hp : ∀ i, i < r → g i ≤ 1 := by
    intro i hi
    unfold g
    split
    · rename_i hi'
      have := hb i hi hi'.1 hi'.2; omega
    · decide
  intro i hi ha
  have := h g hg hp i hi
  simp only [g,if_pos (And.intro hi ha)] at this
  omega

theorem Tail.total (h : Tail M r w) (hs : SInv M) (hr : Rk M rk)
    (hf : Reads M 0 f) (hi : i < M.length) : f i ≤ r * (w+1) + w := by
  classical
  let u := fun a => (Finset.range r).filter fun j => rk false j < a
  have key : ∀ a, ∀ i, i < M.length → rk false i < a → f i ≤ (u a).card * (w+1) + w := by
    intro a
    induction a using Nat.strongRecOn with
    | _ a ih =>
      apply h.clip hs hr hf
      intro j hj hjm hj'
      · have hc : (u (rk false j)).card + 1 ≤ (u a).card := by
          apply Finset.card_lt_card
          constructor
          · intro k hk
            obtain ⟨hk,hl⟩ := Finset.mem_filter.mp hk
            exact Finset.mem_filter.mpr ⟨hk,hl.trans hj'⟩
          · intro he
            have hh := he (show j ∈ u a from Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hj'⟩)
            exact lt_irrefl _ (Finset.mem_filter.mp hh).2
        have hb := Nat.mul_le_mul_right (w+1) hc
        rw [Nat.succ_mul] at hb
        by_cases he : 1 < f j
        · obtain ⟨k,d,hk,hfk⟩ := hf j (Nat.zero_le _) hjm he
          have := ih _ hj' k (hk.valid hjm) (hk.down hs hr hjm)
          have := hk.cost
          omega
        · omega

  have hq := key _ i hi (Nat.lt_succ_self _)
  have hc : (u (rk false i + 1)).card ≤ r :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact hq.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)


theorem region (hs : SInv M) (hr : Rk M rk) (hf : Reads M r f)
    (s : Finset Nat) (hb : 1 ≤ b)
    (ht : ∀ i ∈ s, r ≤ i ∧ i < M.length ∧ ∀ j d, Edge M i j d → j ∈ s ∨ f j ≤ b)
    (hi : i ∈ s) : f i ≤ b + s.card := by
  refine local_bound hs hr s ?_ i hi
  intro i hi he
  obtain ⟨ha,hl,hc⟩ := ht i hi
  obtain ⟨j,d,hj,hf'⟩ := hf i ha hl (by omega)
  exact ⟨hl,j,d,hj,hf',hc j d hj⟩

theorem segment (hs : SInv M) (hr : Rk M rk) (hf : Reads M r f)
    (hb : 1 ≤ b) (hl : r ≤ m) (hn : n ≤ M.length)
    (ht : ∀ i, m ≤ i → i < n → ∀ j d, Edge M i j d → (m ≤ j ∧ j < n) ∨ f j ≤ b)
    (hi : m ≤ i) (hi' : i < n) : f i ≤ b + (n - m) := by
  rw [← Nat.card_Ico]
  refine region hs hr hf _ hb ?_ (Finset.mem_Ico.mpr ⟨hi,hi'⟩)
  intro i hi
  obtain ⟨ha,hc⟩ := Finset.mem_Ico.mp hi
  exact ⟨hl.trans ha,hc.trans_le hn,fun j d he =>
    (ht i ha hc j d he).imp_left Finset.mem_Ico.mpr⟩

end Ytosk.Inverse.Width

#print axioms Ytosk.Inverse.Width.Tail.total
