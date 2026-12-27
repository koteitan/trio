import Inverse.Width
import Ytosk.V3Spine
import Ytosk.V3InvJ

/-! # Only a grandchild through a bump can increase subscript depth -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}

inductive Edge (M : Mat) (i : Nat) : Nat → Nat → Prop
  | parent {j : Nat} (hp : par M 1 i = some j) : Edge M i j 0
  | upgrade {j : Nat} (hu : upg M i = some j) : Edge M i j 0
  | grand {j k : Nat} (hc : j ∈ children M i) (hb : col M j = bump M i)
      (hk : k ∈ children M j) : Edge M i k 1

theorem Edge.cost (h : Edge M i j d) : d ≤ 1 := by cases h <;> decide

theorem Edge.valid (h : Edge M i j d) (hi : i < M.length) : j < M.length := by
  cases h with
  | parent hp => exact (par_lt M 1 _ _ hp).trans hi
  | upgrade hu => exact upg_lt hi hu
  | grand _ _ hk => exact (mem_children hk).2

theorem Edge.row (h : Edge M i j d) (hs : SInv M) : entry M 1 j ≤ entry M 1 i := by
  cases h with
  | parent hp => exact (par1_entry_lt hp).le
  | upgrade hu =>
    obtain ⟨_,_,_,e,_⟩ := upg_facts hu
    exact e.le
  | @grand a _ hc hb hk =>
    have e : entry M 2 a = 1 := (bump_eq hb).2.2
    exact (hs.z1c a j e hk).trans (bump_e1 hb).le

theorem Edge.down (h : Edge M i j d) (hs : SInv M) (hr : Rk M rk) (hi : i < M.length) :
    rk false j < rk false i := by
  have ha := (hr i hi).2.2
  cases h with
  | parent hp =>
    have := par1_entry_lt hp
    exact (ha (by omega)).1 _ hp
  | upgrade hu =>
    have he := upg_e12 hu
    have := hs.z2 i
    exact (ha he.1).2.1 (by omega) _ hu
  | @grand a _ hc hb hk =>
    have he := hs.bumpE2 _ _ hc hb
    have h1 : entry M 1 i ≠ 0 := fun e => absurd (hs.r12 i e) (by omega)
    exact (hr j (mem_children hk).2).1.trans ((ha h1).2.2 (by omega) a hc hb j hk)

def Reads (M : Mat) (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, r ≤ i → i < M.length → 1 < f i →
    ∃ j d, Edge M i j d ∧ f i ≤ f j + d

theorem of_cons (h : Cons M ρ) : Reads M 0 (fun i => depth (ρ.v i)) := by
  intro i _ hi hf
  dsimp only at hf ⊢
  by_contra! hbad
  let n := depth (ρ.v i) - 1
  have hn : 1 ≤ n := by unfold n; omega
  suffices depth (ρ.v i) ≤ n by unfold n at this; omega
  rw [(h i hi).2,vRhs]
  split
  · exact Nat.zero_le _
  have hp : depth (vOpt ρ (par M 1 i)) ≤ n := by
    cases he : par M 1 i with
    | none => exact Nat.zero_le _
    | some j =>
      have := hbad j 0 (.parent he)
      change depth (ρ.v j) ≤ n
      unfold n; omega
  split
  · apply norm
    apply plus hp
    cases he : upg M i with
    | none => exact hn
    | some j =>
      have := hbad j 0 (.upgrade he)
      exact final (by unfold n; omega)
  · apply norm
    apply plus hp
    refine power hn (sum ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hn
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    rw [bumpTerm]; split
    · rename_i hb
      refine power hn (sum ?_)
      intro x hx
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
      have ho : depth (ρ.v k) + 1 ≤ n := by
        have := hbad k 1 (.grand hj hb hk)
        unfold n; omega
      rw [(h k (mem_children hk).2).1,oRhs]
      exact norm (max_le ho (Nat.zero_le _))
    · exact Nat.zero_le _

/-- Any part of a finite graph whose external inputs are bounded contributes at
most its cardinality to the depth. -/
theorem local_bound (hs : SInv M) (hr : Rk M rk) (s : Finset Nat)
    (h : ∀ i ∈ s, b < f i → i < M.length ∧
      ∃ j d, Edge M i j d ∧ f i ≤ f j + d ∧ (j ∈ s ∨ f j ≤ b)) :
    ∀ i ∈ s, f i ≤ b + s.card := by
  intro i
  induction i using (measure (rk false)).wf.induction generalizing s with
  | h i ih =>
    intro hi
    by_cases he : b < f i
    · obtain ⟨hl,j,d,hj,hf,he'⟩ := h i hi he
      have hjr := hj.down hs hr hl
      have hcard := Finset.card_erase_add_one hi
      have hd := hj.cost
      rcases he' with hjs|hjs
      · have ht : f j ≤ b + (s.erase i).card := by
          -- Restrict to predecessors of i to exclude incoming edges.
          let u := s.filter fun a => rk false a < rk false i
          have heq : u ⊆ s.erase i := by
            intro a ha
            obtain ⟨ha,hl'⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ hl',ha⟩
          apply le_trans _ (Nat.add_le_add_left (Finset.card_le_card heq) b)
          refine ih j hjr u ?_ (Finset.mem_filter.mpr ⟨hjs,hjr⟩)
          intro a ha hb
          obtain ⟨ha,hl'⟩ := Finset.mem_filter.mp ha
          obtain ⟨hal,t,p,ht,hft,hst⟩ := h a ha hb
          exact ⟨hal,t,p,ht,hft,hst.imp_left fun hs' => Finset.mem_filter.mpr
            ⟨hs',(ht.down hs hr hal).trans hl'⟩⟩
        omega
      · omega
    · omega

theorem bound (hs : SInv M) (hr : Rk M rk) (h : Reads M 0 f) (hi : i < M.length) :
    f i ≤ 1 + M.length := by
  suffices f i ≤ 1 + (Finset.range M.length).card by simpa using this
  refine local_bound hs hr _ ?_ i (Finset.mem_range.mpr hi)
  intro j hj hf
  have hl := Finset.mem_range.mp hj
  obtain ⟨k,d,hk,he⟩ := h j (Nat.zero_le _) hl hf
  exact ⟨hl,k,d,hk,he,.inl (Finset.mem_range.mpr (hk.valid hl))⟩

end Ytosk.Inverse.Width
#print axioms Ytosk.Inverse.Width.of_cons
#print axioms Ytosk.Inverse.Width.local_bound
