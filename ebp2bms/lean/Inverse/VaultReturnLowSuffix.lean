import Inverse.VaultReturnLowEnd

/-! # Lexicographic comparison after an arbitrary common list of higher children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V e w : T} {B L R : List T}

theorem low_suffix_order (hl : Row (B ++ e::L)) (hr : Row (B ++ R))
    (le : spArg V z (sumN (B ++ e::L)) ≤ spArg V z (sumN (B ++ R)))
    (low : lev e ≤ V) : ¬ Outrun (e::L) R := by
  rintro (⟨x,l,eq⟩|⟨P,l,r,y,x,el,er,lt⟩)
  · obtain ⟨_,w,t,rfl⟩ := hl.1 x (by rw [eq];simp)
    exact le.not_gt (Divergence.compare hl hr
      ⟨B++R,l,[],w,t,by rw [eq,List.append_assoc],by simp,by intro _ _ hm;cases hm⟩)
  have yl : lev y ≤ V := by
    have mem : y ∈ e::L := by rw [el];simp
    rcases List.mem_cons.mp mem with rfl|mem
    · exact low
    exact (lev_le_of_le ((List.pairwise_cons.mp (row_append (a:=V) hl).1.2).1 _ mem)).trans low
  obtain ⟨_,w,t,rfl⟩ := hl.1 y (by rw [el];simp)
  rw [lev_psi] at yl
  rw [er,← List.append_assoc] at hr le
  apply le.not_gt
  exact Divergence.compare hl hr ⟨B++P,l,x::r,w,t,by rw [el,List.append_assoc],rfl,
    of_first (row_append (a:=V) hr).1 lt (fun _ _ _ _ ge lt => (lt.not_ge (yl.trans ge)).elim)⟩

theorem low_suffix_le (hl : Row (B ++ [e])) (hr : Row (B ++ w::R))
    (le : e ≤ w) (low : lev e < V) :
    spArg V z (sumN (B ++ [e])) ≤ spArg V z (sumN (B ++ w::R)) := by
  apply ordered_le hr hl
  rcases le.lt_or_eq with less|rfl
  · obtain ⟨_,s,t,rfl⟩ := hr.1 w (by simp)
    right
    refine ⟨B,R,[e],s,t,rfl,rfl,?_⟩
    intro a b hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨less,fun _ ge => (low.not_ge ge).elim⟩
  exact .inl ⟨R,by simp⟩

theorem prior_lower_child (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (parent : i ∈ CL (M.take b) q) (mem : c ∈ CL (M.take b) i)
    (low : entry M 1 c < entry M 1 i) :
    lev ((valuation (M.take b)).o c) < (valuation (M.take b)).v i := by
  obtain ⟨p,rk,H,h,hh,ok⟩ := safe.at_child hs hv bl parent
  have ch := cl_mem_children mem
  have hi := rank_at_child h parent
  have hc := rank_at_child h mem
  have cl := (mem_children ch).2
  have := cl
  rw [List.length_take] at this
  have := (mem_children ch).1
  rw [(output h hh cl (hc.trans hi)).1,lev_psi]
  apply child_below_parent H h hh (fun nn lt => (ok rk q h hh).1 nn (lt.trans hi)) ch
    ((h.rank _ cl).1.trans hc) hi
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact low

structure LowChild (M : Mat) (x i k : Nat) : Prop where
  child : k ∈ children M i
  low : entry M 1 k ≤ entry M 1 x
  high : entry M 1 x < entry M 1 i

theorem LowChild.zero (hs : standard M) (f : LowChild M x i k)
    (ch : j ∈ children M i) (le : k ≤ j) : entry M 2 j = 0 := by
  by_contra ne
  have mid := (child_mid hs f.child ch le).trans f.low
  exact f.high.not_ge (((sInvXJ_std hs.1 hs.2).2 _ _ ne (mem_children_iff.mp ch).2).trans mid)

theorem LowChild.last (hs : standard M) (f : LowChild M x i k)
    {A : List Nat} (eq : CL (M.take u) i = A ++ [k]) :
    (children (M.take u) i).getLast? = some k := by
  have hk := cl_mem_children (show k ∈ CL (M.take u) i by simp [eq])
  obtain ⟨j,hj⟩ := List.getLast?_eq_some_iff.mp (show (children (M.take u) i).getLast? =
    some ((children (M.take u) i).getLast (List.ne_nil_of_mem hk)) by
      rw [List.getLast?_eq_getLast_of_ne_nil])
  generalize (children (M.take u) i).getLast (List.ne_nil_of_mem hk) = t at hj
  have ord := children_sorted (M.take u) i
  have mem : t ∈ children (M.take u) i := by simp [hj]
  rw [hj] at hk ord ⊢
  rcases List.mem_append.mp hk with early|last
  · have lt := (List.pairwise_append.mp ord).2.2 _ early _ List.mem_cons_self
    rw [children_take,List.mem_filter] at mem
    have hit := zero_take mem.1 (f.zero hs mem.1 lt.le) (of_decide_eq_true mem.2 : t < u)
    have sorted := cl_sorted (M.take u) i
    rw [eq] at sorted hit
    have ini := (List.mem_append.mp hit).resolve_right (by simp [lt.ne'])
    exact (lt.not_gt ((List.pairwise_append.mp sorted).2.2 _ ini _ List.mem_cons_self)).elim
  simp [List.mem_singleton.mp last]


#print axioms low_suffix_order
#print axioms low_suffix_le
#print axioms prior_lower_child
#print axioms LowChild.last
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
