import Inverse.VaultReturnDescendantBounds

/-! # A common child row up to the last old summand at any depth -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure MatchedRow (M : Mat) (x b a u l q : Nat) (A D F : List Nat) : Prop where
  old : CL (M.take (x+u)) (x+l) = A ++ [x+q]
  peer : CL (M.take (a+u)) (a+l) = A.map (· + (a-x)) ++ [a+q]
  left : CL (M.take b) (x+l) = A ++ (x+q)::D
  right : CL M (a+l) = A.map (· + (a-x)) ++ (a+q)::F
  same : (A.map (· + (a-x))).map (valuation M).o = A.map (valuation (M.take b)).o
  lower : Interposed ((valuation (M.take (x+u))).o (x+q))
    ((valuation (M.take (a+u))).o (a+q)) ((valuation (M.take b)).o (x+q))
  base : Interposed ((valuation (M.take (x+u))).v (x+q))
    ((valuation (M.take (a+u))).v (a+q)) ((valuation (M.take b)).v (x+q))

theorem BranchBounds.child (bound : BranchBounds M x b a u m)
    (path : Anc0 M (x+m) i) (ch : k ∈ CL (M.take (x+u)) i) :
    Interposed ((valuation (M.take (x+u))).o k) ((valuation (M.take (a+u))).o (k+(a-x)))
      ((valuation (M.take b)).o k) ∧
    Interposed ((valuation (M.take (x+u))).v k) ((valuation (M.take (a+u))).v (k+(a-x)))
      ((valuation (M.take b)).v k) := by
  have hc := cl_mem_children ch
  have mem := hc
  rw [children_take,List.mem_filter] at mem
  apply bound k (path.trans (anc0_of_child mem.1)) (of_decide_eq_true mem.2)
  intro j hp
  rw [(mem_children_iff.mp hc).2] at hp
  cases hp
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp ch).2).1

theorem BranchBounds.row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (path : Anc0 M (x+m) (x+l)) {A : List Nat}
    (old : CL (M.take (x+u)) (x+l) = A ++ [x+q]) :
    ∃ D F, MatchedRow M x b a u l q A D F := by
  have := path.le
  have := f.before
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  have mem : x+q ∈ CL (M.take (x+u)) (x+l) := by simp [old]
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children mem)
  rw [List.length_take] at le
  have pair := bound.child path mem
  rw [show x+q+(a-x) = a+q by omega] at pair
  have er := f.link.cl (x+l) (by omega) (by rw [List.length_take];omega)
  rw [old,List.map_append,List.map_singleton,show x+l+(a-x) = a+l by omega,
    show x+q+(a-x) = a+q by omega] at er
  obtain ⟨D,ed,fl,_⟩ := extend (Sibling.take (i:=b) hs) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,old] :
      CL ((M.take b).take (x+u)) (x+l) = A ++ [x+q])
  rw [List.take_take,min_eq_left f.len.le] at fl
  obtain ⟨F,ef,fr,_⟩ := extend hs hv f.gap.size.le er
  refine ⟨D,F,old,er,ed,ef,?_,pair.1,pair.2⟩
  rw [fr,List.map_map]
  apply List.map_congr_left
  intro e he
  have h := (bound.child path (show e ∈ CL (M.take (x+u)) (x+l) by rw [old];exact List.mem_append_left _ he)).1
  obtain ⟨B,C,rfl⟩ := List.append_of_mem he
  rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at fl
  exact h.upper.antisymm ((prefix_slot fl (by simp)).2.trans_le h.le)

theorem AllRaised.row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : AllRaised M rk x b i a u m l z') :
    ∃ q A D F, z' < q ∧ q < u ∧ MatchedRow M x b a u z' q A D F := by
  have := cur.more
  have := f.len
  have := f.size
  have seen := child_of_grand (Sibling.take (i:=x+u) hs)
    (by rw [entry_take M 2 (by omega),cur.left.here] : entry _ 2 (x+z') = 0)
    (anc0_to_take cur.on (by omega)) (by rw [List.length_take];omega)
  obtain ⟨A,e,ea⟩ := (nil_or_snoc _).resolve_left (List.ne_nil_of_mem seen)
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children (show e ∈ CL (M.take (x+u)) (x+z') by simp [ea]))
  rw [List.length_take] at le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  obtain ⟨D,F,row⟩ := bound.row hs hv f cur.path ea
  exact ⟨q,A,D,F,by omega,by omega,row⟩


#print axioms AllRaised.row
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
