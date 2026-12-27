import Inverse.VaultThirdOrbit

/-! # Pullback of the valuation equations along the second copy -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Block

structure Shift (P N : Mat) (r L : Nat) : Prop where
  len : N.length = P.length + L
  children_eq : ∀ i, r ≤ i → i < P.length → children N (i+L) = (children P i).map (· + L)
  counted : ∀ i j, r ≤ i → i < P.length → j ∈ children P i →
    (Counted N (i+L) (j+L) ↔ Counted P i j)
  bump_eq : ∀ i j, r ≤ i → i < P.length → j ∈ children P i →
    (col N (j+L) = bump N (i+L) ↔ col P j = bump P i)
  third : ∀ i, r ≤ i → i < P.length → entry N 2 (i+L) = entry P 2 i
  second : ∀ i, r < i → i < P.length → (entry N 1 (i+L) = 0 ↔ entry P 1 i = 0)
  parent : ∀ i, r < i → i < P.length → par N 1 (i+L) = (par P 1 i).map (sft r L)
  upgrade : ∀ i, r < i → i < P.length → upg N (i+L) = (upg P i).map (sft r L)

def pull (r L : Nat) (σ : Valn) : Valn := ⟨fun i => σ.o (i+L), fun i => σ.v (sft r L i)⟩

structure Solves (P : Mat) (r : Nat) (ρ : Valn) : Prop where
  out : ∀ i, r ≤ i → i < P.length → ρ.o i = oRhs P ρ i
  sub : ∀ i, r < i → i < P.length → ρ.v i = vRhs P ρ i

namespace Shift
variable (h : Shift P N r L)
include h

theorem out (hr : r ≤ i) (hi : i < P.length) :
    oRhs N σ (i+L) = oRhs P (pull r L σ) i := by
  have hc (j) (hj : j ∈ children P i) :
      cnt N σ (i+L) (j+L) = cnt P (pull r L σ) i j :=
    cnt_eq_of (h.counted i j hr hi hj) rfl
  unfold oRhs
  rw [h.children_eq _ hr hi,List.map_map,List.map_congr_left
    (show ∀ j ∈ children P i, (cnt N σ (i+L) ∘ (· + L)) j = cnt P (pull r L σ) i j from hc)]
  simp [pull,sft,hr]

theorem sub (hr : r < i) (hi : i < P.length) :
    vRhs N σ (i+L) = vRhs P (pull r L σ) i := by
  have hb (j) (hj : j ∈ children P i) :
      bumpTerm N σ (i+L) (j+L) = bumpTerm P (pull r L σ) i j := by
    obtain ⟨ha,hc⟩ := mem_children hj
    simp only [bumpTerm,h.bump_eq _ _ hr.le hi hj,h.children_eq _ (hr.trans ha).le hc,List.map_map]
    rfl
  have he : vOpt σ ((par P 1 i).map (sft r L)) = vOpt (pull r L σ) (par P 1 i) := by
    cases par P 1 i <;> rfl
  unfold vRhs
  simp only [h.second _ hr hi,h.third _ hr.le hi,h.parent _ hr hi,h.upgrade _ hr hi,he,
    h.children_eq _ hr.le hi,List.map_map]
  rw [List.map_congr_left (show ∀ j ∈ children P i,
    (bumpTerm N σ (i+L) ∘ (· + L)) j = bumpTerm P (pull r L σ) i j from hb)]
  cases upg P i <;> rfl

theorem solves (hs : Solves N r σ) : Solves P r (pull r L σ) := by
  have hn := h.len
  constructor
  · intro i hr hi
    rw [← h.out hr hi];exact hs.out _ (by omega) (by omega)
  intro i hr hi
  rw [← h.sub hr hi,← hs.sub _ (by omega) (by omega)]
  simp [pull,sft,hr.le]
end Shift


theorem shift (h : Case M r L) (hn : 1 ≤ n) : Shift (expand M n) (expand M (n+1)) r L := by
  obtain ⟨d,e,hd,he,hd₀,he₀⟩ := h.delta
  have hx : TRIO.le1 M r (r+L) :=
    ((par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par).2.2.2.2.1
  have hz := h.heights.1
  have hs := h.standard_step n
  have hb := ((sInvX_std' hs.1).resolve_left hs.2).toSInv.bumpE2
  have h₂ : 2 ≤ n+1 := by omega
  have hprod : (n+1-1)*L = n*L := rfl
  have hl := h.length n
  rw [h.step hd₀ he₀ n] at hb hl ⊢
  rw [h.step hd₀ he₀]
  constructor
  · rw [TRIO.gexp_length h.len,hl,Nat.succ_mul,Nat.add_assoc]
  · intro i hr hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show r+a+L = r+L+a by omega]
    exact children_shift2 h.len h.pos h.anc hd₀ h₂ (by simpa using (show a < n*L by omega))
  · intro i j hr hi hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show r+a+L = r+L+a by omega]
    exact counted_copy2 h.len h.pos h.anc hd₀ h₂ hd he hx hz hb (by omega) hj
  · intro i j hr hi hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show r+a+L = r+L+a by omega]
    exact bump_copy2 h.len h.pos h.anc hd₀ h₂ hd he hx hz hb (by omega) hj
  · intro i hr hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show r+a+L = r+L+a by omega]
    exact e2_copy2 h.len h.pos h.anc hd₀ h₂ (by omega)
  · intro i hr hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr.le
    rw [e1_shift2 h.len h.pos h.anc hd₀ h₂ hd he hx (by omega) (by omega)]
    split
    · rename_i hg
      have hu := guard_e1P h.len h.pos h.anc hd₀ h₂ hd he hx (by omega : 0 < a) (by omega) hg
      simp only [Nat.add_sub_cancel] at hu
      omega
    simp
  · intro i hr hi
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr.le
    rw [show r+a+L = r+L+a by omega]
    exact par1_copy2 h.len h.pos h.anc hd₀ h₂ hd he hx (by omega) (by omega)
  intro i hr hi
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr.le
  rw [show r+a+L = r+L+a by omega]
  exact upg_copy2 h.len h.pos h.anc hd₀ h₂ hd he hx hz (by omega) (by omega)

#print axioms shift
#print axioms Shift.solves
end Block
end Ytosk.Inverse.ThirdRow
