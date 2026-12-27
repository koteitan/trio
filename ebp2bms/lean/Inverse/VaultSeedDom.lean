import Inverse.VaultSeedFixed

/-! # A high last summand absorbs every lower preceding contribution -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Indirect
open Extension Extension.Walk V3Main.SeedPF ACpF

theorem high_end {A : List T} (ha : ∀ t ∈ A, isOT t = true ∧ lev t ≤ v)
    (hs : isOT s = true) (hv : v < s) :
    omega (sumN (A ++ [psi s z z])) = psi s z z := by
  have hh : add (sumN A) (psi s z z) = psi s z z := by
    have he := low_sum ha
    apply add_eq_right_of_head_lt
    cases h : sumN A with
    | z => exact z_lt_psi _ _ _
    | psi a b c =>
      rw [h] at he
      exact psi_lt_psi_z_iff.mpr (.inl (he.trans_lt hv))
  rw [sumN_snoc,hh,sf_ot (isOT_psi_zz hs),omega_psi_zz ((z_le _).trans_lt hv).ne' (isOT_psi_zz hs)]

theorem ranked (X : SInvX M) (hr : Rk M rk) (hd : d ∈ children M r)
    (hh : entry M 1 r < entry M 1 d) : rk false d < rk true r := by
  have hm := (mem_children hd).2
  have hl := (mem_children hd).1
  by_cases h : Counted M r d
  · exact (hr _ hm).1.trans ((hr _ (hl.trans hm)).2.1 _ hd h.1 h.2)
  have ht := (not_counted_iff h).resolve_left (fun h => by have := bump_e1 h;omega)
  obtain ⟨b,hb,_,_,hp⟩ := previous X hd (upg_prev_of_topped X.toSInv.uat ht.1 ht.2).2
  have hc : Counted M r b := of_decide_eq_true (List.mem_filter.mp hb).2
  have hi := (hr _ (hl.trans hm)).2.1 _ (cl_mem_children hb) hc.1 hc.2
  have aux {f g : ColCall} (h : ColPath M f g) : rk g.1 g.2 ≤ rk f.1 f.2 := by
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact (decreases hr hs).le.trans ih
  exact (aux hp).trans_lt hi

structure Link (M : Mat) (r d j : Nat) : Prop where
  child : d ∈ children M r
  above : entry M 1 r < entry M 1 d
  after : j ∈ children M r
  via : ∃ b k, b ∈ children M d ∧ col M b = bump M d ∧ k ∈ children M b ∧
    entry M 1 d ≤ entry M 1 k ∧ upg M k = some j

#print axioms high_end
#print axioms ranked

end Indirect
end Ytosk.Inverse.ThirdRow

