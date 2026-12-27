import Inverse.VaultDelayCases
import Ytosk.V3ExpT2H
import Ytosk.V3ExpT2X

/-! # Cutting at any column of height zero on the right branch -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

structure Cut (N : Mat) (p : Nat) : Prop where
  size : p < N.length
  zero : entry N 2 p = 0
  below : ∀ i, p < i → i < N.length → entry N 0 p < entry N 0 i
  std : standard N

namespace Cut
variable (h : Cut N p)
include h

theorem kids (hi : i < p) : children (N.take (p+1)) i = children N i := by
  rw [children_take,List.filter_eq_self]
  intro j hj
  apply decide_eq_true
  obtain ⟨hl,he⟩ := mem_children_iff.mp hj
  by_contra! hn
  exact (h.below j hn hl).not_ge (((par0_spec _).mp he).2.2 p hi hn)

theorem top (hi : i < p) : topped (N.take (p+1)) i = topped N i := by
  unfold topped
  rw [h.kids hi]
  cases he : (children N i).getLast? with
  | none => rfl
  | some j =>
    have hh := List.mem_of_getLast? he
    rw [← h.kids hi] at hh
    have := (mem_children hh).2
    rw [List.length_take] at this
    simp only
    rw [col_take N (by omega : j < p+1),bump_take N (by omega : i < p+1)]

theorem cnt_eq (hi : i < p) (hj : j ∈ children (N.take (p+1)) i) :
    cnt (N.take (p+1)) ρ i j = cnt N ρ i j := by
  have hl := (mem_children hj).2
  rw [List.length_take] at hl
  rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
  · rw [Lift.clean (show entry (N.take (j+1)) 2 j = 0 by rw [entry_take _ _ (by omega),h.zero]),Lift.clean h.zero]
  have hu : (isUpg (N.take (p+1)) j = true ∧ topped (N.take (p+1)) j = true) ↔
      (isUpg N j = true ∧ topped N j = true) := by
    rw [h.top hh,isUpg_take N h.size]
    constructor
    · rintro ⟨⟨k,hk,hk'⟩,ht⟩
      exact ⟨List.any_eq_true.mpr ⟨k,List.mem_range.mpr
        (lt_trans (Nat.lt_of_succ_lt_succ hk) h.size),by simp [hk']⟩,ht⟩
    rintro ⟨he,ht⟩
    obtain ⟨k,_,hk⟩ := List.any_eq_true.mp he
    have hk' : upg N k = some j := by simpa using hk
    have ha := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv.uat
    have hx : j = k+1 := by by_contra hn;rw [ha k j hk' hn] at ht;contradiction
    exact ⟨⟨k,by omega,hk'⟩,ht⟩
  unfold cnt
  simp only [col_take _ (by omega : j < p+1),bump_take N (by omega : i < p+1),hu]

theorem same_o (hi : i < p) : oRhs (N.take (p+1)) ρ i = oRhs N ρ i := by
  unfold oRhs
  rw [List.map_congr_left (fun _ hc => h.cnt_eq (ρ:=ρ) hi hc),h.kids hi]

theorem same_v (hi : i < p) : vRhs (N.take (p+1)) ρ i = vRhs N ρ i := by
  have hil : i < p+1 := by omega
  unfold vRhs
  rw [entry_take N 1 hil,entry_take N 2 hil,par_take N 1 i hil,upg_take N (by omega : i+1 < p+1)]
  have he : ∀ j ∈ children (N.take (p+1)) i, bumpTerm (N.take (p+1)) ρ i j = bumpTerm N ρ i j := by
    intro j hj
    have hl := (mem_children hj).2
    rw [List.length_take] at hl
    unfold bumpTerm
    rw [col_take N (by omega : j < p+1),bump_take N hil]
    rcases (show j ≤ p by omega).eq_or_lt with rfl|hh
    · have hn : col N j ≠ bump N i := fun h' => by
        have := h.zero;rw [e2_of_col h'] at this;contradiction
      rw [if_neg hn,if_neg hn]
    rw [h.kids hh]
  rw [List.map_congr_left he,h.kids hi]

theorem partial_read : Socket.Partial (N.take (p+1)) p (valuation N) := by
  intro i hi
  rw [h.same_o hi,h.same_v hi]
  exact consistent h.std.1 h.std.2 _ (hi.trans h.size)

theorem read (hi : i < p) :
    (valuation N).o i = Pivot.read (N.take (p+1)) i ((valuation N).o p) := by
  have hs := Sibling.take (i:=p+1) h.std
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  obtain ⟨q,hq,hl⟩ := compress_rank hr
  have hh : (N.take (p+1)).length = p+1 := by rw [List.length_take,Nat.min_eq_left h.size]
  have hz : entry (N.take (p+1)) 2 p = 0 := by rw [entry_take _ _ (by omega),h.zero]
  rw [Pivot.read,show (N.take (p+1)).length - 1 = p by omega]
  exact ((Socket.determines hh hz h.partial_read hq hi _).1 (hl i (by omega) true)).symm

#print axioms read
end Cut

structure Case (M : Mat) (r L : Nat) : Prop where
  std : standard M
  len : r+L+1 = M.length
  pos : 0 < L
  par : Ytosk.par M 2 (r+L) = some r

def lower (M : Mat) := (expand M 2).take M.length

namespace Case
variable (h : Case M r L)
include h

theorem inv : SInv M := ((sInvX_std' h.std.1).resolve_left h.std.2).toSInv

theorem heights : entry M 2 r = 0 ∧ entry M 2 (r+L) = 1 := by
  obtain ⟨_,_,_,he,_,_⟩ := (par2_iff M (by have := h.len;omega : r+L < M.length)).mp h.par
  have hi : entry M 2 r < entry M 2 (r+L) := he
  have := h.inv.z2 (r+L)
  omega

theorem one : Ytosk.par M 1 (r+L) = some r :=
  par1_x_r (by have := h.len;omega) h.inv.z2 h.inv.z1c h.par

theorem anc : Anc0 M r (r+L) := anc0_of_par M 2 _ _ h.par

theorem prev : ∃ q, Ytosk.par M 0 (r+L) = some q := by
  have ha := h.anc
  have hn : r ≠ r+L := by have := h.pos;omega
  generalize r+L = p at ha hn ⊢
  cases ha with
  | refl => contradiction
  | step he _ => exact ⟨_,he⟩

theorem delta : ∃ d e, 0 < d ∧ 0 < e ∧
    entry M 0 (r+L) = entry M 0 r + d ∧ entry M 1 (r+L) = entry M 1 r + e := by
  have h0 := anc0_e0_lt h.anc (by have := h.pos;omega)
  have h1 := par1_entry_lt h.one
  exact ⟨_ - entry M 0 r,_ - entry M 1 r,by omega,by omega,
    (Nat.add_sub_of_le h0.le).symm,(Nat.add_sub_of_le h1.le).symm⟩

theorem step (hd : entry M 0 (r+L) = entry M 0 r + d)
    (he : entry M 1 (r+L) = entry M 1 r + e) (n : Nat) :
    expand M n = TRIO.gexp M r L d e n := by
  have ht := h.len
  have hp := h.pos
  have hx : M.length-1 = r+L := by omega
  have hs : TRIO.srow M (M.length-1) = 2 := by
    rw [hx,TRIO.srow,← entry_eq,h.heights.2];rfl
  rw [expand_eq_gexp M n (by omega) (fun he => by
    have := he.2.2;rw [hx,← entry_eq,h.heights.2] at this;omega)
    (by rw [hs,hx];exact h.par),hs,hx]
  simp only [← entry_eq,hd,he,Nat.add_sub_cancel_left]
  rfl

theorem standard_step (n : Nat) : standard (expand M n) :=
  (trio.step (⟨_,h.std⟩ : trio.State) n).2

theorem atomic (ha : Atomic M) (hn : 0 < n) : Atomic (expand M n) := by
  obtain ⟨d,e,h₁,_,hd,he⟩ := h.delta
  rw [h.step hd he]
  exact ⟨List.length_pos_iff.mp (by rw [TRIO.gexp_length h.len];have := Nat.mul_pos hn h.pos;omega),
    fun _ hi hl => positive ha h.len (.inr h₁.ne') hi hl⟩

theorem length (n : Nat) : (expand M n).length = r+n*L := by
  obtain ⟨d,e,_,_,hd,he⟩ := h.delta
  rw [h.step hd he,TRIO.gexp_length h.len]

theorem cut (hn : 2 ≤ n) : Cut (expand M n) (r+L) := by
  obtain ⟨d,e,_,_,hd,he⟩ := h.delta
  obtain ⟨q,hq⟩ := h.prev
  refine ⟨by rw [h.length];have := Nat.mul_le_mul_right L hn;have := h.pos;omega,
    ?_,?_,h.standard_step _⟩
  · rw [h.step hd he,(entry_xprime_g h.len h.pos h.anc hq hd hn).1,h.heights.1]
  rw [h.step hd he]
  exact fun i hi hl => anc0_e0_lt (anc0_N_x h.len h.pos h.anc hq hd hn i hi.le hl) hi.ne

theorem first (hn : 2 ≤ n) : (expand M n).take (r+L+1) = lower M := by
  obtain ⟨Q,hq⟩ := expansion_prefix M hn
  have hl := (h.cut (le_refl 2)).size
  rw [lower,← h.len,hq,List.take_append_of_le_length hl]

theorem read (hn : 2 ≤ n) (hi : i < r+L) :
    (valuation (expand M n)).o i = Pivot.read (lower M) i ((valuation (expand M n)).o (r+L)) := by
  rw [(h.cut hn).read hi,h.first hn]

theorem value (ha : Atomic M) (hn : 2 ≤ n) :
    evaluate (expand M n) = Pivot.read (lower M) 0 ((valuation (expand M n)).o (r+L)) := by
  have hs := h.standard_step n
  rw [Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2,h.read hn (by have := h.pos;omega)]

#print axioms cut
#print axioms value
end Case
end Ytosk.Inverse.ThirdRow
