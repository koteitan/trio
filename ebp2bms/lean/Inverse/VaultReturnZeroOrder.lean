import Inverse.VaultReturnZeroRise

/-! # Compare tails after any common initial block -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroChild.order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true i)) (lower : Broad.BelowRank M rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i)) (sm : rk true i < rk true n)
    (ch : ZeroChild M i k) {A : List Nat} (ed : CL M i = A ++ k::D)
    (row : Row (A.map (valuation M).o ++ E::L))
    (level : (entry M 1 i < entry M 1 k → lev E = succ ((valuation M).v i)) ∧
      (entry M 1 k ≤ entry M 1 i → lev E ≤ (valuation M).v i))
    (hit : psi ((valuation M).v i) (spArg ((valuation M).v i) z (sumN (A.map (valuation M).o ++ E::L))) z ≤
      (valuation M).o i) :
    ¬ Outrun (E::L) ((valuation M).o k::D.map (valuation M).o) := by
  obtain ⟨ik,kl⟩ := mem_children ch.child
  rw [(output h hh (ik.trans kl) sm).1] at hit
  have bound : spArg ((valuation M).v i) z (sumN (A.map (valuation M).o ++ E::L)) ≤ argAt M i :=
    le_of_not_gt (fun lt => hit.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt⟩)))
  rcases lt_or_ge (entry M 1 i) (entry M 1 k) with up|lo
  · exact ch.compare_succ H hv h hh prior lower sharp sm up ed row (level.1 up) bound
  have right := earlier_row h hh (ik.trans kl) sm
  change _ ≤ spArg _ _ (sumN (kids M i)) at bound
  rw [Divergence.kids,ed,List.map_append,List.map_cons] at right bound
  exact low_suffix_order row right bound (level.2 lo)

theorem ZeroChild.order_prior (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (parent : i ∈ CL (M.take b) q)
    (ch : ZeroChild M i k) (kb : k < b) {A : List Nat} (ed : CL (M.take b) i = A ++ k::D)
    (row : Row (A.map (valuation (M.take b)).o ++ E::L))
    (level : (entry M 1 i < entry M 1 k → lev E = succ ((valuation (M.take b)).v i)) ∧
      (entry M 1 k ≤ entry M 1 i → lev E ≤ (valuation (M.take b)).v i))
    (hit : psi ((valuation (M.take b)).v i)
      (spArg ((valuation (M.take b)).v i) z (sumN (A.map (valuation (M.take b)).o ++ E::L))) z ≤
      (valuation (M.take b)).o i) :
    ¬ Outrun (E::L) ((valuation (M.take b)).o k::D.map (valuation (M.take b)).o) := by
  obtain ⟨p,rk,H,h,hh,ok⟩ := safe.at_child hs hv bl parent
  have := (mem_children ch.child).1
  have sm := rank_at_child h parent
  obtain ⟨prev,lower,sharp⟩ := ok rk q h hh
  apply (ch.take kb).order H (prior_part hv _) h hh (fun nn lt => prev nn (lt.trans sm)) _ _ sm ed row _ hit
  · intro _ _ _ g mode a ha lt
    exact lower g mode a ha (lt.trans sm)
  · intro _ _ _ _ g hu lt
    exact sharp g hu (lt.trans sm)
  rw [entry_take M 1 kb,entry_take M 1 (by omega)];exact level

theorem ZeroChild.level (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (parent : i ∈ CL (M.take b) q)
    (ch : ZeroChild M i k) (kb : k < b)
    (up : entry M 1 i < entry M 1 k ↔ entry M 1 x < entry M 1 y)
    (eq : (valuation (M.take b)).v i = E) :
    (entry M 1 x < entry M 1 y → lev ((valuation (M.take b)).o k) = succ E) ∧
    (entry M 1 y ≤ entry M 1 x → lev ((valuation (M.take b)).o k) ≤ E) := by
  rw [← eq]
  refine ⟨fun hi => ch.prior_succ hs hv safe bl parent kb (up.mpr hi),fun lo => ?_⟩
  have f : FlatChild M i k := ⟨ch.child,le_of_not_gt (fun hi => lo.not_gt (up.mp hi)),ch.bot⟩
  exact f.prior hs hv safe bl parent kb


#print axioms ZeroChild.order
#print axioms ZeroChild.order_prior
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
