import Inverse.VaultReturnOnlyOne

/-! # Strict gain in the last common slot

For a counted child, bottom one forces a strict comparison by
the rise lemma applied to that child's own output call.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.strict_slot (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    {A : List Nat} (he : CL (M.take (d+t)) (d+s) = A ++ [c])
    (path : Anc0 M c (d+t)) :
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c ∧
    (valuation (M.take (d+t))).o (d+s) < (valuation (M.take (d+t+1))).o (d+s) := by
  have g := ctx.window
  have := g.before
  have := g.size
  have hc : c ∈ CL (M.take (d+t)) (d+s) := by simp [he]
  obtain ⟨hx,hl⟩ := mem_children (cl_mem_children hc)
  rw [List.length_take] at hl
  have hr := (ctx.slot hv h he).2
  have lt : (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ c)
    rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hr ⊢
    have hu : u < t := by omega
    by_cases hz : entry M 2 (j+u) = 0
    · exact sharp g hu hr hz path
    have sub := ctx.desc hu hr
    by_contra hn
    have tie := sub.tie_or_bad H hv h hh (le_of_not_gt hn)
    have ha := (g.same u hu).2.2
    obtain ⟨b,hb,hp⟩ := child_toward path (by omega) (by omega)
    have bot := (sInvXJ_std H.std.1 H.std.2).1.z2 (d+u)
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have le := X.loc.2.1 _ _ (by omega : entry M 2 (d+u) = 1) hb
    by_cases hz' : entry M 2 b = 0
    · rcases lt_or_eq_of_le hp.le with old|e
      · have e := tie.propagate H hv sub (zero_take hb hz' old) hp le
        exact (sub.zero_child h (fun g hlt h' => sharp g hlt (h'.trans hr)) hb old hz' hp).ne e
      subst b
      exact tie.direct H hv h hh sub hb hz' le
    have hp' := (mem_children_iff.mp hb).2
    have em := le.antisymm ((sInvXJ_std H.std.1 H.std.2).2 _ _ hz' hp')
    have eb : col M b = Ytosk.bump M (d+u) := by
      rw [col_eq_entries,Ytosk.bump,X.r0p _ _ hp',em]
      have := X.z2 b
      rw [show entry M 2 b = 1 by omega]
    exact (sub.strict_bump H hv h hh (fun g hlt h' => sharp g hlt (h'.trans hr))
      ⟨hb,eb⟩ hp).ne tie.equal
  refine ⟨lt,?_⟩
  have ht : (M.take (d+t+1)).take (d+t) = M.take (d+t) :=
    by rw [List.take_take,min_eq_left (by omega)]
  have data : Data (M.take (d+t+1)) (d+t) :=
    ⟨Sibling.take H.std,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
  rw [← ht]
  apply strict_last data (hv _ (by omega)).1.1 (by rw [ht,he] : _ = A ++ [c])
  rw [ht]
  exact (g.old_le H hv h hh (by omega) (by omega : c < d+t) (hr.trans ctx.small)).trans_lt lt

#print axioms Stage.strict_slot
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
