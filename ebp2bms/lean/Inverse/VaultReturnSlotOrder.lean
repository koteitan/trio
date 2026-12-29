import Inverse.VaultReturnSlotBound

/-! # Location of the selected child relative to the matched prefix -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P B : List T} {w : T}

theorem Visit.position (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : Replay M x y i r t) (len : x+t ≤ b) (end' : b ≤ M.length)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (ch : Chase M rk y (kids (M.take b) x) i B) (step : Visit M rk i k a q B P w)
    (hc : c ∈ CL (M.take (i+t)) i) : c ≤ k := by
  have hi : i < M.length := by have := v.size;have := v.pos;omega
  have sm := ch.rank.trans_lt hr
  have bound := step.bound H.std hv v v.pos le_rfl len end'
    (h.sub y hy ((h.rank _ hy).1.trans hr)) (h.sub i hi ((h.rank _ hi).1.trans sm)) ch
  have same := congrArg List.length (v.rows t v.pos le_rfl)
  rw [List.length_map,Divergence.kids,List.length_map] at same
  obtain ⟨A,R,eq⟩ := List.append_of_mem hc
  obtain ⟨S,full,_⟩ := extend H.std hv v.size eq
  rw [eq,List.length_append,List.length_cons] at same
  exact step.after h hh sm full (by omega)

theorem Visit.past (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : Replay M x y i r t) (len : x+t ≤ b) (end' : b ≤ M.length)
    (hy : y < M.length) (hr : rk true y < rk true n)
    (ch : Chase M rk y (kids (M.take b) x) i B) (step : Visit M rk i k a q B P w)
    (hc : c ∈ children M i) (lt : c < i+t) (hk : k < c) :
    upg M (c-1) = some c ∧ topped (M.take (i+t)) c = true := by
  have notmem : c ∉ CL (M.take (i+t)) i :=
    fun hm => hk.not_ge (step.position H hv h hh v len end' hy hr ch hm)
  have child : c ∈ children (M.take (i+t)) i := by
    rw [children_take,List.mem_filter]
    exact ⟨hc,decide_eq_true lt⟩
  have hz : entry M 2 i = 0 := by
    rcases step.next with ⟨_,f,_⟩|⟨_,f⟩ <;> exact f.zero
  have hi := (mem_children hc).1
  have ne : col (M.take (i+t)) c ≠ bump (M.take (i+t)) i := by
    rw [col_take _ lt,bump_take _ (by omega)]
    intro he
    have := (sInvXJ_std H.std.1 H.std.2).1.loc.2.2.1 _ _ hc he
    omega
  have both : isUpg (M.take (i+t)) c = true ∧ topped (M.take (i+t)) c = true := by
    by_contra hn
    exact notmem (List.mem_filter.mpr ⟨child,decide_eq_true (show Counted _ _ _ from ⟨ne,hn⟩)⟩)
  have st := Sibling.take (i:=i+t) H.std
  have jump := (upg_prev_of_topped (sInvXJ_std st.1 st.2).1.toSInv.uat both.1 both.2).2
  rw [upg_take M (by omega)] at jump
  exact ⟨jump,both.2⟩


#print axioms Visit.position
#print axioms Visit.past
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
