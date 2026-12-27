import Inverse.WidthGate
import Ytosk.V3ExpT2X

/-! # Transfers for the shifted copies (last nonzero row 1 or 2) -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}
variable {p : Nat} {P : Mat}

theorem fence_of (he : entry M 2 p = 0)
    (ht : ∀ j, p < j → j < M.length → ∃ i, par M 0 j = some i ∧ p ≤ i) :
    Fence M p := by
  intro i hi j d hj
  cases hj with
  | parent h => exact ((par_lt _ _ _ _ h).trans hi).le
  | upgrade h =>
    obtain ⟨_,_,_,_,h'⟩ := upg_facts h
    rcases h' with h'|⟨_,h'⟩ <;> omega
  | @grand a _ hc hb hk =>
    have ha : a < p := by
      rcases lt_trichotomy a p with hl|hl|hl
      · exact hl
      · subst a; have ht : entry M 2 p = 1 := (bump_eq hb).2.2; omega
      obtain ⟨u,hu,hpu⟩ := ht a hl (mem_children hc).2
      rw [(mem_children_iff.mp hc).2] at hu; cases hu; omega
    by_contra! h
    obtain ⟨u,hu,hpu⟩ := ht j h (mem_children hk).2
    rw [(mem_children_iff.mp hk).2] at hu; cases hu; omega

theorem pull_of (hc : ∀ i, r < i → i < P.length →
      children M (i+L) = (children P i).map (· + L))
    (hp : ∀ i, r < i → i < P.length →
      par M 1 (i+L) = (par P 1 i).map (shift r L))
    (hu : ∀ i, r < i → i < P.length →
      upg M (i+L) = (upg P i).map (shift r L))
    (hb : ∀ i, r < i → i < P.length → ∀ j ∈ children P i,
      col M (j+L) = bump M (i+L) → col P j = bump P i) : Pull M P r L := by
  intro i hi hil j d hj
  cases hj with
  | parent h =>
    rw [hp i hi hil] at h
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k,.parent hk,rfl⟩
  | upgrade h =>
    rw [hu i hi hil] at h
    obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨k,.upgrade hk,rfl⟩
  | grand ha hb' hk =>
    rw [hc i hi hil] at ha
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    have hal := hi.trans (mem_children ha').1
    rw [hc a hal (mem_children ha').2] at hk
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hk
    exact ⟨k,.grand ha' (hb i hi hil a ha' hb') hk',
      by rw [shift,if_pos (hal.trans (mem_children hk').1).le]⟩

section
variable (hl : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 1 (r + L) = some r) (hd : entry M 0 (r+L) = entry M 0 r + d₀)
    (hn : 2 ≤ n) (he : entry M 2 r = 0)
    (he' : d₁ = 0 ∨ d₁ = 1 ∧ entry M 1 (r+L) = entry M 1 r + 1)
include hl hL hp hd hn he he'

theorem pull_shifted (hs : SInv (TRIO.gexp M r L d₀ d₁ (n-1))) :
    Pull (TRIO.gexp M r L d₀ d₁ n) (TRIO.gexp M r L d₀ d₁ (n-1)) r L := by
  have ha := anc0_of_par M 1 _ _ hp
  have hpath := hpath_of_par1 hp ha (by omega)
  have hpos : 0 < d₀ := by have := anc0_e0_lt ha (by omega); omega
  have hg := le1_par1_up (TRIO.le1_refl (by omega)) hp (by omega)
  apply pull_of <;> intro i hi hi' <;> rw [TRIO.gexp_length hl] at hi' <;>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hi.le <;>
    rw [show r+a+L = r+L+a by omega]
  · exact children_shift2 hl hL ha hd hn (by omega)
  · rcases he' with rfl|⟨rfl,_⟩
    · exact par1_copy hl hL ha hd hn hpath (by omega) (by omega)
    · exact par1_copy2 hl hL ha hd hn hpos (by decide) hg (by omega) (by omega)
  · rcases he' with rfl|⟨rfl,_⟩
    · rw [upg_copy hl hL ha hd hn hpath (by omega) (by omega)]
      cases hu : upg (TRIO.gexp M r L d₀ 0 (n-1)) (r+a) with
      | none => rfl
      | some t =>
        have ht : t ≠ r := by
          rintro rfl
          exact upg_ne_e2z hu (by rw [entry_gexp_pre hl (by omega) 2 (by omega),he])
        simp only [Option.map_some,shift,show r < t ↔ r ≤ t by omega]
    · exact upg_copy2 hl hL ha hd hn hpos (by decide) hg he (by omega) (by omega)
  · intro j hj
    rcases he' with rfl|⟨rfl,_⟩
    · exact (bumpchild_copy hl hL ha hd hn (by omega) hj).mp
    · exact (bump_copy2 hl hL ha hd hn hpos (by decide) hg he hs.bumpE2 (by omega) hj).mp

theorem next (hs : SInvX (TRIO.gexp M r L d₀ d₁ n)) (hr : Rk (TRIO.gexp M r L d₀ d₁ n) rk)
    (hs' : SInv (TRIO.gexp M r L d₀ d₁ (n-1))) (ih : Anchored (TRIO.gexp M r L d₀ d₁ (n-1)) r L) :
    Anchored (TRIO.gexp M r L d₀ d₁ n) r L := by
  have ha := anc0_of_par M 1 _ _ hp
  have hpath := hpath_of_par1 hp ha (by omega)
  have hpos : 0 < d₀ := by have := anc0_e0_lt ha (by omega); omega
  have hg := le1_par1_up (TRIO.le1_refl (by omega)) hp (by omega)
  have hn' : n * L = (n-1)*L + L := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have hm : 2*L ≤ n*L := Nat.mul_le_mul_right L hn
  obtain ⟨q,hq⟩ := par0_of_anc ha (by omega)
  have h2 := (entry_xprime_g (d1 := d₁) hl hL ha hq hd hn).1.trans he
  refine iterate hs hr (by rw [TRIO.gexp_length hl,TRIO.gexp_length hl];omega)
    hL (by rw [TRIO.gexp_length hl];omega) (by rw [entry_gexp_pre hl (by omega) _ (by omega),he])
    h2 ?_ ?_ ?_ ?_ (pull_shifted hl hL hp hd hn he he' hs') ih
  · rw [entry_gexp_pre hl (by omega) 1 (show r < r+L by omega)]
    rcases he' with rfl|⟨rfl,h⟩
    · have ht := e1_gexp_shift (d0 := d₀) hl hL hn (a := 0) (by omega)
      simp only [Nat.add_zero,entry_gexp_pre hl (show 1 ≤ n-1 by omega) 1 (show r < r+L by omega)] at ht
      omega
    · rw [entry1_xN hl hL ha hq hd hn h,h]
  · apply fence_of h2
    intro j hj hj'
    rw [TRIO.gexp_length hl] at hj'
    rcases par0_tail2g (d1 := d₁) hl hL ha hq hd hn hj.le hj' with ⟨h,_⟩|⟨i,hi,hi',_⟩
    · omega
    · exact ⟨i,hi,hi'⟩
  · intro m hm'
    rcases he' with rfl|⟨rfl,h⟩
    · rw [par1_root hl hL ha hd hn hpath] at hm'
      exact (par_lt _ _ _ _ hm').le
    · rw [par1_xN hl hL ha hq hd hn h,hp] at hm'
      cases hm'; exact le_rfl
  · intro k hk
    rcases he' with rfl|⟨rfl,h⟩
    · rw [upg_root hl hL ha hd hn hpath (by omega)] at hk
      exact (upgP_root_lt hl hL ha hd hn hk).trans (by omega)
    · exact upg_rootN hl hL ha hd hn hpos (by decide) hg he hk

end

def Family (G : Nat → Mat) : Prop :=
  ∀ n, 1 ≤ n → SInvX (G n) ∧ ∃ rk, Rk (G n) rk

theorem shifted (hl : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 1 (r + L) = some r) (hd : entry M 0 (r+L) = entry M 0 r + d₀)
    (he : entry M 2 r = 0)
    (he' : d₁ = 0 ∨ d₁ = 1 ∧ entry M 1 (r+L) = entry M 1 r + 1)
    (hs : Family (TRIO.gexp M r L d₀ d₁)) (hn : 1 ≤ n) :
    Tail (TRIO.gexp M r L d₀ d₁ n) r (2+L+L) := by
  have ha := anc0_of_par M 1 _ _ hp
  obtain ⟨hsn,hrr⟩ := hs n hn
  have h : Anchored (TRIO.gexp M r L d₀ d₁ n) r L := by
    clear hsn hrr
    induction n,hn using Nat.le_induction with
    | base =>
      obtain ⟨hs1,rk,hr⟩ := hs 1 le_rfl
      exact start hs1.toSInv hr (by rw [TRIO.gexp_length hl,one_mul])
    | succ n hn ih =>
      obtain ⟨hs',rk,hr⟩ := hs (n+1) (by omega)
      exact next hl hL hp hd (by omega) he he' hs' hr (hs n hn).1.toSInv ih
  apply h.tail hsn.toSInv
  · rw [TRIO.gexp_length hl]; have := Nat.mul_le_mul_right L hn; omega
  · rw [entry_gexp_pre hl hn _ (by omega),he]
  intro k hk
  rcases he' with rfl|⟨rfl,_⟩
  · exact upgP_root_lt (n := n+1) hl hL ha hd (by omega) hk
  · have hpos : 0 < d₀ := by have := anc0_e0_lt ha (by omega); omega
    have hg := le1_par1_up (TRIO.le1_refl (by omega)) hp (by omega)
    exact upgP_r (n := n+1) hl hL ha hd (by omega) hpos (by decide) hg he hk

end Ytosk.Inverse.Width
#print axioms Ytosk.Inverse.Width.shifted
