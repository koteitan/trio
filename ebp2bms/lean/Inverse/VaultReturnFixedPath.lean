import Inverse.VaultReturnFixedBefore

/-! # Every earlier term of the actual target is fixed all along a chase -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B P R L : List T} {w U : T}

theorem map_split {A : List Nat} {f : Nat → T} (he : A.map f = P ++ w::R) :
    ∃ D c E, A = D ++ c::E ∧ D.map f = P ∧ f c = w := by
  induction P generalizing A with
  | nil =>
    cases A with
    | nil => cases he
    | cons c E => exact ⟨[],c,E,rfl,rfl,(List.cons.inj he).1⟩
  | cons x P ih =>
    cases A with
    | nil => cases he
    | cons d A =>
      obtain ⟨e,h⟩ := List.cons.inj he
      obtain ⟨D,c,E,rfl,rfl,hc⟩ := ih h
      exact ⟨d::D,c,E,rfl,by simp [e],hc⟩

theorem Chase.absorbs (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n) (hz : entry M 2 y = 0)
    (ch : Chase M rk y B i L) :
    entry M 2 i = 0 ∧ (valuation M).v y ≤ (valuation M).v i ∧
      Absorbs ((valuation M).v y) ((valuation M).v i) := by
  induction ch with
  | start => exact ⟨hz,le_rfl,fun _ _ _ => rfl⟩
  | move path step ih =>
    refine ⟨step.next.bottom,ih.2.1.trans step.ge,ih.2.2.trans step.ge ?_⟩
    rw [step.value]
    have ge := step.ge
    rw [step.value] at ge
    rcases child_increment H h hh (fun nn hr => prev nn (hr.trans_le path.rank))
      (path.rank.trans_lt small) ih.1 step.child ge with eq|⟨S,eq⟩
    · rw [eq];exact fun _ _ _ => rfl
    rw [eq];exact fun _ _ h => add_omega_absorb h

theorem RaisedAt.fixed_prefix (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (g : Chain M d j t)
    (rise : RaisedAt M d j t s c) (hz : entry M 2 c = 1)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (u : isOT U = true) (gt : (valuation M).v (j+s) < U)
    (abs : Absorbs ((valuation M).v (j+s)) U)
    (target : kids (M.take (d+t+1)) (d+s) = (P ++ [w]) ++ R) (le : U < lev w) :
    P.map (sh ((valuation M).v (j+s)) U) = P := by
  rw [List.append_assoc,List.singleton_append] at target
  obtain ⟨D,b,E,he,rfl,rfl⟩ := map_split target
  have := g.before
  have := g.size
  have := rise.late
  have := H.len
  have st := Sibling.take (i:=d+t+1) H.std
  have good := (hv _ (by omega : d+t+1 < M.length)).1.1
  have hm : b ∈ CL (M.take (d+t+1)) (d+s) := by simp [he]
  have child := cl_mem_children hm
  rw [o_cl_eq (consistent st.1 st.2) good (mem_children child).2,lev_psi] at le
  rw [children_take,List.mem_filter] at child
  have hl : b < d+t+1 := of_decide_eq_true child.2
  have branch := rise.branch H.std hz
  obtain ⟨high,top⟩ := branch.high b child.1 (by omega)
  have zero := (g.same s (by omega)).2.2.trans rise.bottom
  have take : (M.take p).take (d+t+1) = M.take (d+t+1) := by
    rw [List.take_take,min_eq_left (by omega)]
  rw [eq] at abs gt ⊢
  rw [← take] at he abs gt le ⊢
  exact fixed_take (Sibling.take H.std) (prior_part hv p) H.pre ht
    (by rw [entry_take M 2 (by omega),zero]) (by rw [List.length_take];omega) he
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) u gt abs le


#print axioms Chase.absorbs
#print axioms RaisedAt.fixed_prefix
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
