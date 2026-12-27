import Inverse.WidthHorizontal

/-! # A uniform bound on the subscript depth in every fundamental sequence -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}
variable {p : Nat} {P : Mat}

/-- Quadratic in the *original* length. -/
def budget (m : Nat) := m * (3+m+m) + (2+m+m)

theorem from_tail {w : Nat} (hs : SInv P) (hr : Rk P rk) (hf : Reads P 0 f)
    (hi : i < P.length) (ht : Tail P r w) (ha : r ≤ m) (hb : w ≤ 2+m+m) :
    f i ≤ budget m :=
  (ht.total hs hr hf hi).trans (Nat.add_le_add (Nat.mul_le_mul ha (by omega)) hb)

theorem unit (hs : SInvX M) (hp : par M 1 i = some r) : entry M 1 i = entry M 1 r + 1 := by
  have hi := par_lt M 1 i r hp
  obtain ⟨j,hj,hji⟩ := anc0_child (anc0_of_par _ _ _ _ hp) hi.ne
  have := par1_between hp j hji (par_lt M 0 j r hj)
  have := hs.r1s j r hj
  have := par1_entry_lt hp
  omega

theorem copies (hs : SInvX M) (hl : r+L+1 = M.length) (hL : 0 < L)
    (hp : par M (TRIO.srow M (r+L)) (r+L) = some r)
    (hd : d₀ = if 0 < TRIO.srow M (r+L) then entry M 0 (r+L) - entry M 0 r else 0)
    (he : d₁ = if 1 < TRIO.srow M (r+L) then entry M 1 (r+L) - entry M 1 r else 0)
    (hg : Family (TRIO.gexp M r L d₀ d₁)) (hn : 1 ≤ n)
    (hf : Reads (TRIO.gexp M r L d₀ d₁ n) 0 f)
    (hi : i < (TRIO.gexp M r L d₀ d₁ n).length) : f i ≤ budget M.length := by
  obtain ⟨hs',rk,hr⟩ := hg n hn
  have ha := anc0_of_par _ _ _ _ hp
  have h0 : entry M 0 r < entry M 0 (r+L) := anc0_e0_lt ha (by omega)
  have ht : TRIO.srow M (r+L) ≤ 2 := by unfold TRIO.srow; split_ifs <;> omega
  by_cases h : TRIO.srow M (r+L) = 0
  · simp only [h,lt_self_iff_false,not_lt_zero,if_false] at hp hd he
    subst d₀ d₁
    exact from_tail hs'.toSInv hr hf hi (Horizontal.unshifted hl hL hp hn hs hs'.toSInv hr)
      (by omega) (by omega)
  have h1 : par M 1 (r+L) = some r := by
    rcases show TRIO.srow M (r+L) = 1 ∨ TRIO.srow M (r+L) = 2 by omega with heq|heq <;>
      rw [heq] at hp
    · exact hp
    · exact par1_of_par2 hs.z2 hs.toSInv.z1c (by omega) hp
  have hu := unit hs h1
  have h2 := e2_r_zero h1 ha (by omega) hs.z2 hs.toSInv.z1c
  rw [if_pos (by omega)] at hd
  have hg' := shifted hl hL h1 (show entry M 0 (r+L) = entry M 0 r + d₀ by omega) h2
    (d₁ := d₁) (by split at he <;> omega) hg hn
  exact from_tail hs'.toSInv hr hf hi hg' (by omega) (by omega)

theorem uniform (hs : Std M) (hne : M ≠ SRO) (hf : Reads (expand M n) 0 f)
    (hi : i < (expand M n).length) : f i ≤ budget M.length := by
  have hx := (sInvXJ_std hs hne).1
  have easy : (expand M n).length ≤ M.length → f i ≤ budget M.length := by
    intro he
    obtain ⟨rk,hr⟩ := rk_std (.exp n hs) (expand_ne_SRO hs n)
    have := bound (sInv_expand hx n) hr hf hi
    unfold budget; omega
  by_cases hM : M.length < 2
  · apply easy; rw [expand_short hM];simp
  rcases expand_cases M n (by omega) with he|⟨r,hp,he⟩
  · apply easy; rw [he,List.length_take];omega
  have hl := par_lt _ _ _ _ hp
  rcases Nat.eq_zero_or_pos n with hn|hn
  · subst n; apply easy; rw [he,gexp_n0,List.length_take];omega
  have hz : ¬ (TRIO.entry M 0 (M.length - 1) = 0 ∧ TRIO.entry M 1 (M.length - 1) = 0 ∧
      TRIO.entry M 2 (M.length - 1) = 0) := by
    rintro ⟨h0,_⟩
    have : TRIO.entry M 0 r < TRIO.entry M 0 (M.length-1) :=
      anc0_e0_lt (anc0_of_par _ _ _ _ hp) hl.ne
    omega
  rw [he] at hf hi
  have hq : r + (M.length-1-r) = M.length-1 := by omega
  refine copies hx (r := r) (L := M.length-1-r) (by omega) (by omega) (by rw [hq];exact hp)
    (by rw [hq];rfl) (by rw [hq];rfl) ?_ hn hf hi
  intro m _
  rw [← expand_eq_gexp M m (by omega) hz hp]
  exact ⟨sInvX_expand hx m,rk_std (.exp m hs) (expand_ne_SRO hs m)⟩


theorem every (hs : Std M) (hne : M ≠ SRO) (n : Nat) :
    Short (budget M.length + 1) (evaluate (expand M n)) := by
  obtain ⟨ρ,rk,hc,hr,he⟩ := evaluate_val (.exp n hs) (expand_ne_SRO hs n)
  rw [← he]
  exact deep hc hr (by omega) (fun i hi => Nat.lt_succ_of_le (uniform hs hne (of_cons hc) hi))

theorem marker (hs : Std M) (hne : M ≠ SRO) (n : Nat) :
    evaluate (expand M n) < readTerm (Common.marker (budget M.length)).1 := by
  have h := val_lt_Om1 (evaluate_val (.exp n hs) (expand_ne_SRO hs n))
  have hs' := every hs hne n
  unfold Common.marker
  rw [read_write]
  cases e : evaluate (expand M n) with
  | z => exact z_lt_psi _ _ _
  | psi a b c =>
    rw [e] at h hs'
    have ha := lt_one_iff.mp ((lt_om_iff.mp h).resolve_left (by simp))
    rw [Short] at hs'
    exact psi_lt_psi.mpr (.inr (.inl ⟨ha,lt_tower (hs'.2.2.1.le.trans (by omega))⟩))

end Ytosk.Inverse.Width
#print axioms Ytosk.Inverse.Width.uniform
#print axioms Ytosk.Inverse.Width.every
#print axioms Ytosk.Inverse.Width.marker
