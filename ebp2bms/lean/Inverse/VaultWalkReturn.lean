import Inverse.VaultWalkRelay

/-! # A high component in a subscript forces a return to the parent level -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem excess_output (h : Ready M ρ rk i) (hk : k < M.length)
    (hr : rk true k < rk true i) (hv : ρ.v k ≤ ρ.v i) (hx : Excess (ρ.v i) b (ρ.o k)) :
    ρ.v k = ρ.v i ∧ psi (ρ.v i) b z ≤ ρ.o k := by
  obtain ⟨x,hx,hb⟩ := hx
  obtain ⟨w,hw⟩ := o_psi_sub h.cons hk
  rw [sf_ot (h.sub _ hk ((h.rank _ hk).1.trans hr))] at hw
  have ho := h.out k hk hr
  rw [hw] at hx ho ⊢
  rcases lt_or_eq_of_le hv with hv|hv
  · simp [comps,show lt (ρ.v k) (ρ.v i) = true from hv] at hx
  rw [hv] at hx ho ⊢
  refine ⟨rfl,psi_le_psi_arg (hb.trans ?_)⟩
  have hn : ¬ lt (ρ.v i) (ρ.v i) = true := lt_irrefl (ρ.v i)
  simp [comps,hn,comps_nil_of_le (h.sub _ h.size (h.rank _ h.size).1) le_rfl] at hx
  exact hx.elim (fun he => he.le) (fun hm => (comps_lt ho x hm).le)

structure ReturnAt (M : Mat) (ρ : Valn) (rk : Bool → Nat → Nat)
    (i j q d k : Nat) (b : T) : Prop where
  sibling : q ∈ children M i
  after : j ≤ q
  raised : entry M 1 i < entry M 1 q
  two : entry M 2 q = 1
  old : rk false q ≤ rk false j
  bumpChild : d ∈ children M q
  shape : col M d = bump M q
  grand : k ∈ children M d
  small : entry M 1 k < entry M 1 q
  early : rk true k < rk false q
  same : ρ.v k = ρ.v i
  cmp : psi (ρ.v i) b z ≤ ρ.o k

theorem returns (h : Ready M ρ rk i) (hs : standard M) (ht : Twins M ρ)
    (hj : j ∈ children M i) (h₁ : entry M 1 i < entry M 1 j) (h₂ : entry M 2 j = 1)
    (hr : rk false j < rk true i) (hb : Below (ρ.v j) b)
    (hx : Excess (ρ.v i) b (ρ.v j)) : ∃ q d k, ReturnAt M ρ rk i j q d k b := by
  have X := (sInvXJ_std hs.1 hs.2).1
  suffices ∀ n q, rk false q = n → q ∈ children M i → entry M 1 i < entry M 1 q →
      entry M 2 q = 1 → j ≤ q → rk false q ≤ rk false j →
      Excess (ρ.v i) b (ρ.v q) → ∃ q d k, ReturnAt M ρ rk i j q d k b from
    this _ j rfl hj h₁ h₂ le_rfl le_rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hn hq h₃ h₄ hjq hl hex
    have hv : ρ.v q ≤ ρ.v j := by
      rcases lt_or_eq_of_le hjq with hh|rfl
      · exact twins_le X ht hj hq hh h₃ h₄
      exact le_rfl
    have hrq := hl.trans_lt hr
    obtain ⟨d,k,hd,he,hk,hrk,hx'⟩ := from_grand h hq h₃ h₄ hrq (hb.down hv) hex
    rcases lt_or_ge (entry M 1 k) (entry M 1 q) with hlt|hge
    · have hm := (mem_children hk).2
      have hr' := hrk.trans hrq
      have hw := low h hs ht (h.rank _ h.size).1 hq hd he hk ((h.rank _ hm).1.trans hr') hlt
      obtain ⟨hv',hcmp⟩ := excess_output h hm hr' hw hx'
      exact ⟨q,d,k,hq,hjq,h₃,h₄,hl,hd,he,hk,hlt,hrk,hv',hcmp⟩
    obtain ⟨_,hg,hg₁,hg₂,hg',hx''⟩ := relay h X hq h₃ hd he hk hge hrk hrq
      ((z_le _).trans_lt hb.whole) hx'
    have := (mem_children hd).1
    have := (mem_children hk).1
    exact ih _ (hg'.trans_eq hn) (k+1) rfl hg hg₁ hg₂ (by omega) (hg'.le.trans hl) hx''

#print axioms returns
end Walk
end Ytosk.Inverse.Extension

