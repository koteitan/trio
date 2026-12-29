import Inverse.VaultReturnPrefixSteps

/-! # Compare lists of children in two proper prefixes at a common subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Thin.take (thin : Thin M i) (ib : i < b) : Thin (M.take b) i := by
  refine ⟨by rw [entry_take M 2 ib,thin.1],?_⟩
  intro k hk
  rw [children_take,List.mem_filter] at hk
  rw [entry_take M 2 (of_decide_eq_true hk.2 : k < b),thin.2 _ hk.1]

theorem PriorSafe.at_child (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (ch : i ∈ CL (M.take b) k) :
    ∃ p rk, Data (M.take b) p ∧ Ready (M.take b) (valuation (M.take b)) rk k ∧
    Earlier (M.take b) (valuation (M.take b)) rk k ∧ Safe (M.take b) p := by
  obtain ⟨lt,len⟩ := mem_children (cl_mem_children ch)
  have := len
  rw [List.length_take] at this
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have H := prior_data hs hv bl
  obtain ⟨rk,hr⟩ := rk_std H.std.1 H.std.2
  have v := hv _ bl
  exact ⟨p,rk,H,⟨consistent H.std.1 H.std.2,hr,lt.trans len,
      fun _ l _ => v.1.1.ot_v _ l,fun _ l _ => v.1.1.ot_o _ l⟩,
    fun e _ _ => (v.2 e).1,safe _ bl⟩

theorem Thin.prefix_bound (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (ch : i ∈ CL (M.take b) k) (thin : Thin M i) :
    ∀ e ∈ kids (M.take b) i, lev e ≤ succ ((valuation (M.take b)).v i) := by
  obtain ⟨p,rk,H,h,hh,ok⟩ := safe.at_child hs hv bl ch
  have len := (mem_children (cl_mem_children ch)).2
  rw [List.length_take] at len
  have sm := rank_at_child h ch
  apply (thin.take (by omega : i < b)).earlier_row_bound H h hh _ sm
  exact fun nn lt => (ok rk k h hh).1 nn (lt.trans sm)

theorem Thin.prefix_order (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (ch : i ∈ CL (M.take b) k) (thin : Thin M i)
    {L : List T} (row : Row L) (bound : ∀ e ∈ L, lev e ≤ succ ((valuation (M.take b)).v i))
    (hit : spArg ((valuation (M.take b)).v i) z (sumN L) ≤ argAt (M.take b) i) :
    ¬ Outrun L (kids (M.take b) i) := by
  obtain ⟨p,rk,H,h,hh,ok⟩ := safe.at_child hs hv bl ch
  have len := (mem_children (cl_mem_children ch)).2
  have := len
  rw [List.length_take] at this
  have sm := rank_at_child h ch
  obtain ⟨prev,lower,sharp⟩ := ok rk k h hh
  apply (thin.take (by omega : i < b)).no_outrun H (prior_part hv _) h hh
    (fun nn lt => prev nn (lt.trans sm)) _ _ sm len le_rfl row bound hit
  · intro _ _ _ g mode s hu lt
    exact lower g mode s hu (lt.trans sm)
  intro _ _ _ _ g hu lt
  exact sharp g hu (lt.trans sm)

theorem Thin.compare_prefix (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (ul : u < M.length)
    (ci : i ∈ CL (M.take b) k) (ca : a ∈ CL (M.take u) c)
    (left : Thin M i) (right : Thin M a)
    (same : (valuation (M.take b)).v i = (valuation (M.take u)).v a)
    (le : (valuation (M.take b)).o i ≤ (valuation (M.take u)).o a) :
    ¬ Outrun (kids (M.take b) i) (kids (M.take u) a) := by
  have si := Sibling.take (i:=b) hs
  have sa := Sibling.take (i:=u) hs
  have il := (mem_children (cl_mem_children ci)).2
  have al := (mem_children (cl_mem_children ca)).2
  have gi := (hv _ bl).1.1
  have ga := (hv _ ul).1.1
  have ci' := consistent si.1 si.2
  apply right.prefix_order hs hv safe ul ca (cl_vals ci' gi il)
  · rw [← same];exact left.prefix_bound hs hv safe bl ci
  rw [o_cl_eq ci' gi il,o_cl_eq (consistent sa.1 sa.2) ga al,same] at le
  exact le_of_not_gt fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩))


#print axioms Thin.compare_prefix
#print axioms Thin.prefix_order
#print axioms Thin.prefix_bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
