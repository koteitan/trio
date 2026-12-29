import Inverse.VaultReturnBranchMap

/-! # Plain and raised steps of the branch comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

def BranchStep (M : Mat) (i j t : Nat) (V U : T) :=
  (valuation (M.take (j+t))).v j = U ∧
    ∃ d, j = i+d ∧ BranchMap (M.take (i+t)) (M.take (j+t)) i d V U

theorem plain_step (hs : standard M) (hv : Prior M)
    (hdj : d < j) (ht : 0 < t) (hl : j+t ≤ M.length)
    (hi : entry M 2 d = 0) (hj : entry M 2 j = 0) (same : Aligned M d j t)
    (h : ∀ x, d < x → x ≤ d+t → entry M 0 d < entry M 0 x)
    (sync : ∀ u, u < t → (valuation (M.take (d+t))).o (d+u) =
      (valuation (M.take (j+t))).o (j+u) ∧
      (valuation (M.take (d+t))).v (d+u) = (valuation (M.take (j+t))).v (j+u))
    (base : (valuation (M.take (d+t))).v d = V) :
    BranchStep M d j t V V := by
  have lift : Lift (M.take (j+t)) (M.take (d+t)) j d t := by
    refine ⟨⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hj],?_⟩,
      ⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,?_,?_,?_⟩
    · intro a ha
      apply path_of_depth (by omega)
      intro x hx hx'
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx.le
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
      have := (same u (by omega)).1
      have := h (d+u) (by omega) (by omega)
      omega
    · intro a ha
      apply path_of_depth (by omega)
      intro x hx hx'
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact h x hx (by omega)
    · intro a ha
      rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
        entry_take M 0 (by omega),entry_take M 0 (by omega)]
      exact (same a ha).1.symm
    · intro a ha
      rw [entry_take M 1 (by omega),entry_take M 1 (by omega)]
      exact (same a ha).2.1.symm
    · intro a ha
      rw [entry_take M 2 (by omega),entry_take M 2 (by omega)]
      exact (same a ha).2.2.symm
  have good := (hv _ (by omega : d+t < M.length)).1.1
  have v := good.ot_v d (by rw [List.length_take];omega)
  rw [base] at v
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hdj.le
  refine ⟨?_,b,rfl,lift.flip.branchMap (Sibling.take hs) good v base sync⟩
  simpa only [Nat.add_zero] using (sync 0 ht).2.symm.trans (by simpa using base)

theorem Heart.branchStep (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (f : Heart M i (i+d) r)
    (hr : rk false (i+d) < rk true n) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) (ht : 1 < t) :
    BranchStep M i (i+d) t ((valuation M).v i) ((valuation M).v (i+d)) := by
  have frame := f.frame hs pos match' hl (by omega)
  have := f.before
  have good := (hv _ (by omega : i+t < M.length)).1.1
  obtain ⟨left,right⟩ := f.fixed_roots hs hv pos match' hl ht
  refine ⟨right,d,rfl,?_⟩
  have val (x : Nat) := frame.map_value (x:=x) good ?outside (by rw [right];exact h.sub _ f.guard.2.1 hr)
    (by rw [left,right];exact strict_guard h f.guard f.before.ne' hr)
    (f.guarded_children hs match' hl)
  case outside =>
    intro x m hx hl' he hm
    rw [List.length_take] at hl'
    rw [read_prefix hs hv (by omega : x < i+t) (by omega : m < x) (by omega) he]
    apply read_prefix hs hv (by omega : x < i+d+t) (by omega : m < x) hl
    rcases he with e|e
    · left
      rwa [par_take M 1 _ (by omega),← par_take M 1 _ (by omega : x < i+t)]
    obtain ⟨lt,eq⟩ := upg_of_take e
    rw [upg_take M (by omega)]
    exact .inr eq
  refine ⟨frame.size,fun _ hx => frame.kids _ hx.le,fun _ hx => frame.cl hx.le,
    fun x hx l k hk => (frame.bump_eq x k hx.le l hk).mpr,?_,
    fun x hx l => mt (frame.middle_zero x hx l).mp,fun _ hx => frame.bot _ hx.le,?_,?_⟩
  · intro x hx l k hk jump
    rw [frame.jump _ hx l,jump,Option.map_some,sft,if_pos hk]
  · intro x hx l g
    have gt := guard_high frame.left good g hx
    have e := (val x true hx.le l).1 g
    have e' := (val x false hx.le l).1 g
    simp only [valB,cond_true,cond_false] at e e'
    rw [← left,← right,e,e',o_cl_eq (consistent frame.left.1 frame.left.2) good l,shO_eq_sh gt]
    exact ⟨rfl,rfl⟩
  intro x hx l g
  exact ⟨(val x true hx.le l).2 g,(val x false hx.le l).2 g⟩


#print axioms plain_step
#print axioms Heart.branchStep
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
