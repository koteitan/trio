import Inverse.VaultReturnStableFrame

/-! # All earlier summands agree and the final shared summand is bracketed -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L R : List T} {w e : T}

theorem Outrun.cancel (h : ¬ Outrun (B ++ L) (B ++ R)) : ¬ Outrun L R := by
  induction B with
  | nil => exact h
  | cons b B ih => exact ih (fun win => h (win.cons _))

theorem map_cancel {A : List Nat} {f g : Nat → T}
    (inc : ∀ c ∈ A, f c ≤ g c)
    (le : ¬ Outrun (A.map g ++ L) (A.map f ++ R)) : A.map g = A.map f := by
  induction A with
  | nil => rfl
  | cons c A ih =>
    have eq := (inc _ List.mem_cons_self).antisymm
      (le_of_not_gt (fun gt => le (.inr ⟨[],_,_,_,_,rfl,rfl,gt⟩)))
    rw [List.map_cons,List.map_cons,eq] at le ⊢
    exact congrArg _ (ih (fun _ h => inc _ (List.mem_cons_of_mem _ h)) (fun win => le (win.cons _)))

theorem head_le (h : ¬ Outrun (e::L) (w::R)) : e ≤ w :=
  le_of_not_gt (fun gt => h (.inr ⟨[],_,_,_,_,rfl,rfl,gt⟩))

structure StableTail (M : Mat) (x b a u m l : Nat) (D F : List Nat) : Prop where
  old : ∃ A, CL (M.take (x+u)) (x+m) = A ++ [x+l] ∧
    CL (M.take (a+u)) (a+m) = A.map (· + (a-x)) ++ [a+l] ∧
    CL (M.take b) (x+m) = A ++ (x+l)::D ∧
    CL M (a+m) = A.map (· + (a-x)) ++ (a+l)::F
  low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  tail : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l) →
    ¬ Outrun (D.map (valuation (M.take b)).o) (F.map (valuation M).o)
  change : (valuation (M.take (a+u))).o (a+l) = (valuation M).o (a+l) → F ≠ []

set_option maxHeartbeats 800000 in
theorem StableFrame.tail (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n)
    (f : StableFrame M x b a r u m)
    (gain : (valuation (M.take (a+u))).o (a+m) < (valuation M).o (a+m))
    (hh : Earlier M (valuation M) rk n) :
    ∃ l D F, StableTail M x b a u m l D F := by
  have := f.inside
  have := f.before
  have := f.len
  have := f.size
  have al := f.gap.size
  have xm := (mem_children f.left).1
  obtain ⟨A,c,eq⟩ := (nil_or_snoc _).resolve_left f.seen
  have sizes (i) (hi : i ∈ CL (M.take (x+u)) (x+m)) : x+m < i ∧ i < x+u := by
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children hi)
    rw [List.length_take] at le
    omega
  have := sizes c (by simp [eq])
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  have map := f.link.cl _ xm (by rw [List.length_take];omega)
  rw [eq,List.map_append,List.map_singleton,show x+m+(a-x) = a+m by omega,
    show x+l+(a-x) = a+l by omega] at map
  obtain ⟨D,ed,sd,_⟩ := extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,eq] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])
  rw [List.take_take,min_eq_left f.len.le] at sd
  obtain ⟨F,ef,sf',root⟩ := extend H.std hv al.le map
  have first := f.first
  have second := f.second
  rw [Divergence.kids,Divergence.kids,map,ed,List.map_append,List.map_append,
    List.map_singleton,List.map_cons,sd,List.map_map] at first
  have va := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have vx := (hv _ f.size).1.1.ot_v _ (by rw [List.length_take];omega : x < (M.take b).length)
  have same := map_cancel (le:=first) (by
    intro j hj
    obtain ⟨lt,le⟩ := sizes j (by rw [eq];exact List.mem_append_left _ hj)
    have hl : j < (M.take (x+u)).length := by rw [List.length_take];omega
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(f.link.high _ (by omega) hl g).1]
      exact le_sh vx va f.lt.le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ hl)
    exact (f.link.low _ (by omega) hl g).1.ge)
  rw [same] at first
  rw [Divergence.kids,Divergence.kids,ed,ef,List.map_append,List.map_append,
    List.map_cons,List.map_cons,sd,sf',List.map_map,same] at second
  have sub := Outrun.cancel second
  refine ⟨l,D,F,⟨A,eq,map,ed,ef⟩,head_le (Outrun.cancel first),head_le sub,?_,?_⟩
  · intro e win
    rw [e] at sub
    exact sub (win.cons _)
  intro e nil
  have st := Sibling.take (i:=a+u) H.std
  have sm := (rank_at_child h f.right).trans hr
  rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),(output h hh (by omega) sm).1,root,t2B,
    map,ef,nil,List.map_append,List.map_append,sf',List.map_singleton,List.map_singleton,e] at gain
  exact (lt_irrefl _ gain)


#print axioms StableFrame.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
