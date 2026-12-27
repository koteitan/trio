import Inverse.WidthPrefix

/-! # Bounding a new copy root independently of the number of copies -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}
variable {p : Nat} {P : Mat}

/-- A backward upgrade target cannot end in a bump. The grandchildren
read through bumps therefore have strictly lower row 1. -/
theorem strict (hs : SInvX M) (hu : upg M p = some i) (hi : i < p)
    (hc : j ∈ children M i) (hb : col M j = bump M i) (hk : k ∈ children M j) :
    entry M 1 k < entry M 1 i := by
  by_contra! he
  have ht := hs.toSInv.uat p i hu (by omega)
  have hl := (hs.loc.2.2.2 i j k hc hb hk he).2.2.2
  simp [topped,hl,hb] at ht

/-- A horizontal boundary for the subscript dependencies. -/
def Fence (M : Mat) (p : Nat) : Prop := ∀ i, i < p → ∀ j d, Edge M i j d → j ≤ p

theorem low (hs : SInv M) (hr : Rk M rk) (hf : Reads M (r+1) f)
    (hpre : ∀ i, i < r → f i ≤ 1) (hp : p < M.length) (he : entry M 2 r = 0)
    (hrow : entry M 1 p ≤ entry M 1 r + 1) (hcut : Fence M p)
    (hi : r < i) (hi' : i < p) (he' : entry M 1 i < entry M 1 p) :
    f i ≤ 1 + (p - r) := by
  let s := (Finset.Ico (r+1) p).filter fun k => entry M 1 k < entry M 1 p
  have hcard : s.card ≤ p - r := by
    apply le_trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ico]; omega
  apply le_trans _ (Nat.add_le_add_left hcard 1)
  refine region hs hr hf s le_rfl ?_
    (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hi'⟩,he'⟩)
  intro a ha
  obtain ⟨ha,hrow'⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha,hal⟩ := Finset.mem_Ico.mp ha
  refine ⟨ha,hal.trans hp,?_⟩
  intro j d hj
  rcases lt_or_ge j r with hl|hl
  · exact .inr (hpre j hl)
  have hjl := hcut a hal j d hj
  have hje := (hj.row hs).trans_lt hrow'
  have hne : j ≠ r := by
    rintro rfl
    cases hj with
    | parent h => have := par1_entry_lt h; omega
    | upgrade h => exact upg_ne_e2z h he
    | grand hc _ hk => have := (mem_children hc).1; have := (mem_children hk).1; omega
  have hnp : j ≠ p := by rintro rfl; exact lt_irrefl _ hje
  exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hje⟩)

theorem gate (hs : SInvX M) (hr : Rk M rk) (hf : Reads M (r+1) f)
    (hpre : ∀ i, i < r → f i ≤ 1) (hp : p < M.length) (hrp : r < p)
    (he : entry M 2 r = 0) (he' : entry M 2 p = 0)
    (hrow : entry M 1 p ≤ entry M 1 r + 1) (hcut : Fence M p)
    (hpar : ∀ m, par M 1 p = some m → m ≤ r) (hu : ∀ k, upg M p = some k → k < p)
    (hroot : f r ≤ 2 + (p-r)) : f p ≤ 2 + (p-r) := by
  have prev : ∀ j, j ≤ r → f j ≤ 2 + (p-r) := by
    intro j hj
    rcases hj.eq_or_lt with rfl|h
    · exact hroot
    · have := hpre j h; omega
  by_cases hfp : 1 < f p
  · obtain ⟨j,d,hj,hf'⟩ := hf p hrp hp hfp
    cases hj with
    | parent h => exact hf'.trans (prev j (hpar j h))
    | grand hc hb _ => have := hs.toSInv.bumpE2 _ _ hc hb; omega
    | upgrade h =>
      apply hf'.trans
      have hjp := hu j h
      by_cases hjr : j ≤ r
      · exact prev j hjr
      by_cases hjf : 1 < f j
      · obtain ⟨k,d,hk,hk'⟩ := hf j (by omega) (by omega) hjf
        obtain ⟨m,hm,hm',hcol,_⟩ := upg_spec h
        have h2 := e2_of_col hcol
        cases hk with
        | parent h' =>
          rw [hm'] at h'; cases h'
          exact hk'.trans (prev _ (hpar _ hm))
        | upgrade h' => have := upg_e12 h'; have := hs.z2 j; omega
        | grand hc hb hk =>
          have hlt := strict hs h hjp hc hb hk
          rw [e1_of_col hcol] at hlt
          have hkp := hcut j hjp k 1 (.grand hc hb hk)
          have hne : k ≠ p := by rintro rfl; exact lt_irrefl _ hlt
          have hkr := (mem_children hc).1
          have hkr' := (mem_children hk).1
          have := low hs.toSInv hr hf hpre hp he hrow hcut (i := k) (by omega) (by omega) hlt
          omega
      · omega
  · omega


def shift (r L i : Nat) : Nat := if r ≤ i then i + L else i

/-- Column reads transport from a later block to the shorter expansion. -/
def Pull (M P : Mat) (r L : Nat) : Prop :=
  ∀ i, r < i → i < P.length → ∀ j d, Edge M (i+L) j d →
    ∃ k, Edge P i k d ∧ j = shift r L k

def Anchored (M : Mat) (r L : Nat) : Prop :=
  ∀ f, Reads M (r+1) f → (∀ i, i < r → f i ≤ 1) →
    f r ≤ 2 + L → ∀ i, i < M.length → f i ≤ 2 + L + L

theorem start (hs : SInv M) (hr : Rk M rk) (hl : M.length = r + L) :
    Anchored M r L := by
  intro f hf hp hfr i hi
  have prev : ∀ j, j ≤ r → f j ≤ 2 + L := by
    intro j hj
    rcases hj.eq_or_lt with rfl|h
    · exact hfr
    · have := hp j h; omega
  by_cases hh : i ≤ r
  · have := prev i hh; omega
  have ht : f i ≤ 2 + L + (M.length - (r+1)) := by
    refine segment hs hr hf (by omega) le_rfl le_rfl ?_ (by omega) hi
    intro a _ ha j d hj
    rcases le_or_gt j r with h|h
    · exact .inr (prev j h)
    · exact .inl ⟨h,hj.valid ha⟩
  omega

theorem iterate (hs : SInvX M) (hr : Rk M rk)
    (hl : M.length = P.length + L) (hL : 0 < L) (hp : r + L < M.length)
    (he : entry M 2 r = 0) (he' : entry M 2 (r+L) = 0)
    (hrow : entry M 1 (r+L) ≤ entry M 1 r + 1) (hcut : Fence M (r+L))
    (hpar : ∀ m, par M 1 (r+L) = some m → m ≤ r)
    (hu : ∀ k, upg M (r+L) = some k → k < r+L)
    (hcopy : Pull M P r L) (ih : Anchored P r L) : Anchored M r L := by
  intro f hf hpre hroot i hi
  have hnext : f (r+L) ≤ 2 + L := by
    simpa using gate hs hr hf hpre hp (by omega) he he' hrow hcut hpar hu (by simpa)
  by_cases heq : r+L ≤ i
  · let g := fun j => f (shift r L j)
    have hg : Reads P (r+1) g := by
      intro a ha ha' hga
      have eq : g a = f (a+L) := by simp [g,shift,show r ≤ a by omega]
      rw [eq] at hga ⊢
      obtain ⟨j,d,hj,hfj⟩ := hf (a+L) (by omega) (by omega) hga
      obtain ⟨k,hk,rfl⟩ := hcopy a ha ha' j d hj
      exact ⟨k,d,hk,hfj⟩
    have hgp : ∀ i, i < r → g i ≤ 1 := by
      intro i h
      simpa [g,shift,not_le.mpr h] using hpre i h
    have := ih g hg hgp (by simpa [g,shift] using hnext) (i-L) (by omega)
    rwa [show g (i-L) = f i by simp [g,shift,show r ≤ i-L by omega,show i-L+L = i by omega]] at this
  by_cases hh : i ≤ r
  · rcases hh.eq_or_lt with rfl|h
    · omega
    · have := hpre i h; omega
  have ht : f i ≤ 2 + L + (r + L - (r+1)) := by
    refine segment hs.toSInv hr hf (by omega) le_rfl hp.le ?_ (by omega) (by omega)
    intro a ha ha' j d hj
    have hjp := hcut a ha' j d hj
    rcases lt_trichotomy j r with h|h|h
    · have := hpre j h; exact .inr (by omega)
    · subst j; exact .inr hroot
    · rcases hjp.eq_or_lt with h'|h'
      · subst j; exact .inr hnext
      · exact .inl ⟨h,h'⟩
  omega

theorem Anchored.tail (h : Anchored M r L) (hs : SInv M)
    (hr : r < M.length) (he : entry M 2 r = 0) (hu : ∀ k, upg M r = some k → k < r) :
    Tail M r (2 + L + L) := by
  intro f hf hp
  refine h f (fun i hi => hf i (by omega)) hp ?_
  by_contra! heq
  obtain ⟨j,d,hj,hf'⟩ := hf r le_rfl hr (by omega)
  cases hj with
  | parent h => have := hp j (par_lt _ _ _ _ h); omega
  | upgrade h => have := hp j (hu j h); omega
  | grand hc hb _ => have := hs.bumpE2 _ _ hc hb; omega

end Ytosk.Inverse.Width

#print axioms Ytosk.Inverse.Width.gate
#print axioms Ytosk.Inverse.Width.iterate

