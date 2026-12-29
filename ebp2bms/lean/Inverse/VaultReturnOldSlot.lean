import Inverse.VaultReturnNoMiddle

/-! # The same counted position in the initial, source and final branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w e : T}

structure OldSlot (M : Mat) (x b i k a u m : Nat) (e : T) : Prop where
  pos : 0 < m
  inside : m < u
  left : ∃ A, CL (M.take (x+u)) x = A ++ [x+m]
  source : ∃ D, CL (M.take (i+u)) i = D ++ [i+m]
  right : ∃ R, CL (M.take (a+u)) a = R ++ [a+m]
  first : i+m ∈ CL M i
  second : a+m ∈ CL M a
  before : i+m ≤ k
  term : e = (valuation (M.take b)).o (x+m)
  tall : Tall ((valuation M).v a) e
  sub : (valuation M).o (i+m) ≤ e
  low : (valuation (M.take (a+u))).o (a+m) ≤ e
  high : e ≤ (valuation M).o (a+m)
  inc : (valuation (M.take (a+u))).o (a+m) < (valuation M).o (a+m)
  copy : (valuation (M.take (a+u))).o (a+m) =
    sh ((valuation (M.take b)).v x) ((valuation M).v a) ((valuation (M.take (x+u))).o (x+m))
  tie : (valuation (M.take (a+u))).o (a+m) = e →
    sh ((valuation (M.take b)).v x) ((valuation M).v a) e = e

theorem OldTerm.align (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (old : OldTerm M (d+s) a r u P w) :
    ∃ m e, OldSlot M (d+s) (d+t+1) i k a u m e := by
  have := ctx.window.before
  have := ctx.window.size
  have := v.len
  have := v.long
  have := v.finish.size
  have := last.heart.before
  have bl : d+t+1 < M.length := by omega
  have il : i+u < M.length := by omega
  have al := old.gap.size
  obtain ⟨R,z',e,S,er,len,slot,low,high,inc,tall⟩ := old.slot
  obtain ⟨T',full⟩ := (last.path.move last.toVisit).sublist
  rw [slot,List.append_assoc,List.cons_append] at full
  obtain ⟨m,A,pos,inside,rfl,ea,la,term,copy⟩ := aligned_last H.std hv v.finish.same
    v.len.le bl.le al.le v.finish.pos v.finish.rows er full (by simp)
  rw [List.length_map] at la
  rw [eq] at copy
  obtain ⟨_,ea',stable,_⟩ := extend H.std hv al.le er
  have sizes (t) (pos : 0 < t) (le : t ≤ u) :
      (CL (M.take (i+t)) i).length = (CL (M.take (d+s+t)) (d+s)).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (v.prior t pos le)
  have count := sizes u v.finish.pos le_rfl
  rw [ea,List.length_append,List.length_singleton] at count
  rcases nil_or_snoc (CL (M.take (i+u)) i) with nil|⟨D,z',ed⟩
  · simp [nil] at count
  obtain ⟨m',_,_,same,rfl⟩ := v.start.last_slot H.std hv (by omega) il.le sizes ea ed
  obtain rfl : m = m' := by omega
  rw [ed,List.length_append,List.length_singleton] at count
  obtain ⟨_,ed',_⟩ := extend H.std hv il.le ed
  have sm := last.path.rank.trans_lt ctx.small
  have before := last.toVisit.after h hh sm ed' (by omega)
  refine ⟨m,e,pos,inside,⟨_,ea⟩,⟨_,ed⟩,⟨_,er⟩,by simp [ed'],by simp [ea'],before,term,tall,
    ?_,low,high,inc,copy,?_⟩
  · obtain ⟨z',C,drop,lt,_⟩ := last.drop
    rw [Divergence.kids,ed',List.map_append,List.map_cons] at drop
    rcases len.lt_or_eq with l|l
    · have le := congrArg (List.take (R.length+1)) drop
      rw [take_slot (by simp;omega),List.take_append_of_le_length l] at le
      have old := congrArg (List.take (R.length+1)) slot
      rw [List.take_append_of_le_length l,take_slot (by simp)] at old
      exact (prefix_slot (le.trans old) (by simp;omega)).2.le
    have he := (prefix_slot slot.symm (by simpa using l)).2
    exact ((prefix_slot drop (by simp;omega)).2.trans_lt lt).le.trans_eq he.symm
  intro tie
  have strict : R.length < P.length := by
    refine len.lt_of_ne ?_
    intro h'
    have nil : S = [] := List.length_eq_zero_iff.mp (by
      have le := congrArg List.length slot
      simp only [List.length_map,List.length_append,List.length_nil,List.length_cons] at le
      omega)
    have win := old.win
    rw [slot,nil,Divergence.kids,er,List.map_append,List.map_singleton,← stable,tie] at win
    rcases win with ⟨z',D,he⟩|⟨A,B,C,z',t,h₁,h₂,lt⟩
    · have := congrArg List.length he
      simp at this
    exact lt.ne (prefix_slot (h₂.symm.trans h₁) rfl).2
  have fix := v.fixed
  rw [eq] at fix
  have old := congrArg (List.take (R.length+1)) slot
  rw [List.take_append_of_le_length strict,take_slot (by simp)] at old
  have fixed := congrArg (List.take (R.length+1)) fix
  rw [← List.map_take,old,List.map_append,List.map_cons] at fixed
  exact (prefix_slot fixed (by simp)).2


#print axioms OldTerm.align
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
