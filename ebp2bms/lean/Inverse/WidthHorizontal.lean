import Inverse.WidthCopy

/-! # The unshifted copies. Only an upgrade can cross between copies. -/
namespace Ytosk.Inverse.Width
open T
variable {x y s a b c : T} {M : Mat} {ρ : Valn} {n m i j k : Nat}
variable {r L d d₀ d₁ q t x' b : Nat} {f : Nat → Nat} {rk : Bool → Nat → Nat}
variable {p : Nat} {P : Mat}
namespace Horizontal
section
variable (hl : r + L + 1 = M.length) (hL : 0 < L)
    (hp : par M 0 (r + L) = some r) (hn : 1 ≤ n) (hk : k < n)
include hl hL hp hn hk
local notation "N" => TRIO.gexp M r L 0 0 n
local notation "a₀" => r + k * L

omit hL hp hn in
theorem ends : a₀ + L ≤ (N).length := by
  rw [TRIO.gexp_length hl]
  have := Nat.mul_le_mul_right L hk
  rw [Nat.succ_mul] at this
  omega

theorem child (hi : a₀ ≤ i) (hi' : i < a₀ + L) (hj : j ∈ children N i) :
    j < a₀ + L := by
  rw [show i = r + (k*L+(i-a₀)) by omega, children_copy0 hl hL hp hn hk (by omega)] at hj
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
  have := of_decide_eq_true (List.mem_filter.mp hu).2
  unfold shk; split <;> omega

theorem back (hi : a₀ ≤ i) (hi' : i < a₀ + L) (hj : Anc0 N j i) (hj' : j < i) :
    j < r ∨ a₀ ≤ j := by
  have ha := mem_ancL_of_anc hj hj'.ne
  rw [show i = r + (k*L+(i-a₀)) by omega, ancL_copy0 hl hL hp hn hk _ (by omega)] at ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  unfold shk; split <;> omega

theorem edge (hi : a₀ ≤ i) (hi' : i < a₀ + L) (h : Edge N i j d) :
    j < r ∨ (a₀ ≤ j ∧ j < a₀ + L) ∨
      (j = a₀ + L ∧ k+1 < n ∧ entry M 2 r ≠ 0 ∧ entry N 1 i = entry M 1 r) := by
  cases h with
  | parent h =>
    have hl' := par_lt _ _ _ _ h
    have := back hl hL hp hn hk hi hi' (anc0_of_par _ _ _ _ h) hl'
    omega
  | upgrade h =>
    obtain ⟨_,_,_,e,hc⟩ := upg_facts h
    rcases hc with hc|⟨ha,hj⟩
    · by_cases hj : j < a₀ + L
      · exact .inr (.inl ⟨by omega,hj⟩)
      have hl' := upg_lt (hi'.trans_le (ends hl hk)) h
      rw [TRIO.gexp_length hl] at hl'
      have hkn : k+1 < n := by
        by_contra! h'
        have := Nat.mul_le_mul_right L h'
        rw [Nat.succ_mul] at this
        omega
      have hcol : col N j = col M r := by
        rw [show j = r+(k+1)*L by rw [Nat.succ_mul];omega,col_root0 hl hL hp hn hkn]
      exact .inr (.inr ⟨by omega,hkn,fun h' => upg_ne_e2z h
        ((congrArg (fun v => v.2.2) hcol).trans h'),
        e.symm.trans (congrArg (fun v => v.2.1) hcol)⟩)
    · have := back hl hL hp hn hk hi hi' ha hj; omega
  | grand hc _ hj =>
    have ha := child hl hL hp hn hk hi hi' hc
    have hu := hi.trans (mem_children hc).1.le
    exact .inr (.inl ⟨hu.trans (mem_children hj).1.le,child hl hL hp hn hk hu ha hj⟩)

theorem descend (hx : SInvX M) (hj : j ∈ children N a₀)
    (hb : col N j = bump N a₀) (hi : i ∈ children N j) :
    entry N 1 i < entry M 1 r := by
  rw [show a₀ = r + (k*L+0) by omega, children_copy0 hl hL hp hn hk hL] at hj
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
  obtain ⟨huc,hul⟩ := List.mem_filter.mp hu
  have hl' := of_decide_eq_true hul
  have hr : r < u := (mem_children huc).1
  rw [col_shk hl hL hp hn hk hl',show a₀ = r + (k*L+0) by omega,bump_copy0 hl hn hk hL] at hb
  rw [show shk r (k*L) u = r + (k*L+(u-r)) by rw [shk,if_pos hr.le];omega,
    children_copy0 hl hL hp hn hk (by omega), Nat.add_sub_of_le hr.le] at hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hvc,hvl⟩ := List.mem_filter.mp hv
  rw [entry_shk hl hL hp hn hk (of_decide_eq_true hvl)]
  by_contra! he
  obtain ⟨l,he'⟩ := List.getLast?_eq_some_iff.mp (hx.loc.2.2.2 r u v huc hb hvc he).2.2.2
  have hmem : r+L ∈ children M r := mem_children_iff.mpr ⟨by omega,hp⟩
  have hs := children_sorted M r
  rw [he'] at hs hmem
  rcases List.mem_append.mp hmem with hg|hg
  · have := (List.pairwise_append.mp hs).2.2 _ hg u List.mem_cons_self; omega
  · simp at hg; omega


theorem small (hx : SInvX M) (hs : SInv N) (hr : Rk N rk) (hf : Reads N r f)
    (hpre : ∀ i, i < r → f i ≤ 1) (he : entry M 2 r ≠ 0) :
    f a₀ ≤ 1 + L := by
  let s := (Finset.Ico a₀ (a₀ + L)).filter fun i => i = a₀ ∨ entry N 1 i < entry M 1 r
  have hcard : s.card ≤ L := by
    apply le_trans (Finset.card_filter_le _ _)
    rw [Nat.card_Ico]; omega
  apply le_trans _ (Nat.add_le_add_left hcard 1)
  refine region hs hr hf s le_rfl ?_ (Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,.inl rfl⟩)
  intro i hi
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
  obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp hi
  refine ⟨by omega,hb.trans_le (ends hl hk),?_⟩
  intro j d hj
  rcases hi' with rfl|hlt
  · cases hj with
    | parent h =>
      have hj := par_lt _ _ _ _ h
      have := back hl hL hp hn hk ha hb (anc0_of_par _ _ _ _ h) hj
      exact .inr (hpre j (by omega))
    | upgrade h =>
      have h2 : entry N 2 a₀ = entry M 2 r :=
        congrArg (fun v => v.2.2) (col_root0 hl hL hp hn hk)
      have := (upg_e12 h).2
      have := hs.z2 a₀
      omega
    | grand hc hb' hj =>
      have hu := (mem_children hc).1
      have hv := (mem_children hj).1
      have hj' := child hl hL hp hn hk hu.le (child hl hL hp hn hk ha hb hc) hj
      exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hu.trans hv).le,hj'⟩,
        .inr (descend hl hL hp hn hk hx hc hb' hj)⟩)
  · rcases edge hl hL hp hn hk ha hb hj with h|h|h
    · exact .inr (hpre j h)
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr h,.inr ((hj.row hs).trans_lt hlt)⟩)
    · exact (hlt.ne h.2.2.2).elim

theorem block (hx : SInvX M) (hs : SInv N) (hr : Rk N rk) (hf : Reads N r f)
    (hpre : ∀ i, i < r → f i ≤ 1) (hi : a₀ ≤ i) (hi' : i < a₀+L) :
    f i ≤ 1 + L + L := by
  have ht : f i ≤ 1 + L + (a₀ + L - a₀) := by
    refine segment hs hr hf (by omega) (by omega) (ends hl hk) ?_ hi hi'
    intro a ha ha' j d hj
    rcases edge hl hL hp hn hk ha ha' hj with h|h|⟨h,hkn,he,_⟩
    · have := hpre j h; exact .inr (by omega)
    · exact .inl h
    · right
      rw [h,show a₀ + L = r + (k+1)*L by rw [Nat.succ_mul];omega]
      exact small hl hL hp hn hkn hx hs hr hf hpre he
  omega

omit hk in
theorem unshifted (hx : SInvX M) (hs : SInv N) (hr : Rk N rk) :
    Tail N r (1+L+L) := by
  intro f hf hpre i hi
  rcases lt_or_ge i r with h|h
  · have := hpre i h; omega
  rw [TRIO.gexp_length hl] at hi
  obtain ⟨k,q,hk,hq,rfl⟩ := TRIO.gexp_pos_decomp hL h hi
  exact block hl hL hp hn hk hx hs hr hf hpre (by omega) (by omega)

end
end Horizontal
end Ytosk.Inverse.Width
#print axioms Ytosk.Inverse.Width.Horizontal.unshifted
