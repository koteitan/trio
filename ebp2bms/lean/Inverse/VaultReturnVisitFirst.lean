import Inverse.VaultReturnTriplePrefix

/-! # Initial comparison of the two high triples at a visit -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P R : List T} {w : T}
theorem Visit.first (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (step : Visit M rk i k a q L P w)
    (hl : b < M.length) (len : x+1 < b)
    (left : FirstHigh M x) (right : FirstHigh M i)
    (fl : Triple M (x+1)) (fr : Triple M (i+1)) (l : x+1+2 < b)
    (total : kids (M.take b) x = (P ++ [w]) ++ R)
    (fixed : P.map (sh ((valuation (M.take b)).v x) ((valuation M).v a)) = P)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i) :
    i+1 < k ∧ rk false (i+1) < rk true i ∧
      BoundIndex ((valuation (M.take b)).v x) ((valuation M).v a)
        ((valuation M).v (i+1)) ((valuation (M.take b)).v (x+1)) := by
  have st := Sibling.take (i:=b) hs
  have chi : x+1 ∈ children (M.take b) x := by
    rw [children_take,List.mem_filter];exact ⟨left.child,decide_eq_true len⟩
  obtain ⟨A,ea⟩ := first_counted st chi
    (by rw [entry_take M 1 (by omega),entry_take M 1 len,left.mid];omega)
  obtain ⟨B,eb⟩ := first_counted hs right.child (by rw [right.mid];omega)
  have mem : i+1 ∈ CL M i := by rw [eb];simp
  have rc := rank_at_child h mem
  have ci := (mem_children right.child).2
  have ck : i+1 < k := by
    refine lt_of_le_of_ne (mem_children (cl_mem_children step.child)).1 ?_
    rintro rfl
    rcases step.place with eq|⟨ha,_⟩
    · have := step.next.bottom
      rw [eq,right.top] at this
      contradiction
    rw [fr.empty hs] at ha
    contradiction
  refine ⟨ck,(h.rank _ ci).1.trans rc,?_⟩
  obtain ⟨e,D,er,lt,_⟩ := step.drop
  rw [Divergence.kids,ea,List.map_cons,o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1
    (mem_children chi).2,(fl.take l).empty st] at total
  rw [Divergence.kids,eb,List.map_cons,(output h hh ci (rc.trans hr)).1,fr.empty hs] at er
  change Om ((valuation (M.take b)).v (x+1)) :: _ = _ at total
  change Om ((valuation M).v (i+1)) :: _ = _ at er
  cases P with
  | nil =>
    have eq := (List.cons.inj total).1
    have sm := (List.cons.inj er).1.trans_lt (lt.trans_eq eq.symm)
    have strict := (psi_lt_psi_z_iff.mp sm).resolve_right (fun h => (lt_irrefl z) h.2)
    have tall := (step.tall w (by simp)).2.above
    rw [← eq,Om,lev_psi] at tall
    exact ⟨tall,strict.le,fun h => (strict.ne h).elim⟩
  | cons d P =>
    have eq := (List.cons.inj total).1
    have tie := (psi.inj ((List.cons.inj er).1.trans eq.symm)).1
    have tall := (step.tall d (by simp)).2.above
    rw [← eq,Om,lev_psi] at tall
    have fix := (List.cons.inj fixed).1
    rw [← eq,Om,sh_psi_gt ((le.trans step.ge).trans_lt tall)] at fix
    exact ⟨tall,tie.le,fun _ => (psi.inj fix).1⟩


#print axioms Visit.first
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
