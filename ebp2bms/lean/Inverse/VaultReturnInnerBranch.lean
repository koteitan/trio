import Inverse.VaultReturnInnerReplay

/-! # The new pivot dominates the entire matched child row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {A : List Nat}

theorem HighPivot.prefix_length (pivot : HighPivot M rk i B Q E)
    (left : B = P ++ L) (right : kids M i = P ++ R) :
    P.length ≤ Q.length := by
  obtain ⟨S,es⟩ := pivot.front
  obtain ⟨X,U,eu,gt⟩ := pivot.drop
  by_contra! lt
  have eq := congrArg (List.take (Q.length+1)) (left.symm.trans es)
  have eq' := congrArg (List.take (Q.length+1)) (right.symm.trans eu)
  rw [List.take_append_of_le_length lt,List.append_assoc,List.singleton_append,
    take_slot (by omega)] at eq
  rw [List.take_append_of_le_length lt,take_slot (by omega)] at eq'
  exact gt.ne (prefix_slot (eq'.symm.trans eq) rfl).2

theorem HighPivot.tall_slot (pivot : HighPivot M rk i B Q E)
    (left : B = P ++ w::L) (right : kids M i = P ++ R) :
    Tall ((valuation M).v i) w := by
  have le := pivot.prefix_length left right
  have e := congrArg (List.take (Q.length+1)) left
  obtain ⟨S,es⟩ := pivot.front
  rw [es,List.append_assoc,List.singleton_append,take_slot (by omega),
    take_slot (by omega)] at e
  simp only [Nat.add_sub_cancel_left,Nat.sub_self,List.take_zero] at e
  exact pivot.high _ (by rw [e];simp)

theorem old_high_branch (hs : standard M) (zero : entry M 2 i = 0)
    (path : Anc0 M i (u-1)) (old : CL (M.take u) i = A ++ [k]) (top : entry M 2 k = 1) :
    HighBranch M i (u-1) := by
  have mem : k ∈ CL (M.take u) i := by simp [old]
  have ch := cl_mem_children mem
  rw [children_take,List.mem_filter] at ch
  refine ⟨path,?_⟩
  intro j hj le
  have bot : entry M 2 j ≠ 0 := by
    intro h
    have sub := zero_take hj h (by have := (mem_children hj).1;omega : j < u)
    have lt : j ≤ k := by
      have ord := cl_sorted (M.take u) i
      rw [old] at sub ord
      rcases List.mem_append.mp sub with he|he
      · exact ((List.pairwise_append.mp ord).2.2 _ he _ List.mem_cons_self).le
      rw [List.mem_singleton.mp he]
    have z : ZeroChild M i j := ⟨hj,zero,h⟩
    have := z.zero hs ch.1 lt
    omega
  have gt := lt_of_not_ge (fun lo => bot (flat_zero hs zero lo hj))
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r1s _ _ (mem_children_iff.mp hj).2
  have := X.z2 j
  exact ⟨by omega,by omega⟩

namespace ActivePath

theorem ZeroNode.more (hs : standard M) (gap : HeartGap M x a r u)
    (size : x+u < M.length) (cur : ZeroNode M rk x b i a u m l z')
    (high : FirstHigh M (a+z')) : z'+1 < u := by
  have := cur.old
  have := gap.size
  by_contra! le
  have old := cur.old
  have path := cur.active
  rw [show x+u=x+z'+1 by omega] at path
  have hl : x+z'+1 < M.length := by omega
  have ch := cl_mem_children (child_of_grand hs cur.left.here path hl)
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp high.child).2
  have := X.r1s _ _ (mem_children_iff.mp ch).2
  have := X.z2 (x+z'+1)
  have := high.mid
  have := high.top
  have := gap.same.depth old
  have := cur.bridge.offset
  have := gap.same.base gap.pos (by omega)
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [heartCol,TRIO.collt,show x+u=x+z'+1 by omega,show a+u=a+z'+1 by omega] at drop
  split at drop <;> omega

end ActivePath



structure InnerStart (M : Mat) (x b y t : Nat) : Prop where
  long : 1 < t
  before : x < y
  len : x+t < b
  size : b < M.length
  rightLen : y+t < M.length
  zero : entry M 2 x = 0
  bot : entry M 2 y = 0
  same : (valuation (M.take b)).v x = (valuation M).v y
  mem : ∃ c, x ∈ CL (M.take b) c
  active : Anc0 M x (x+t)
  left : HighBranch M x (x+t-1)
  right : HighBranch M y (y+t-1)
  common : ∀ q, q < (kids (M.take (y+t)) y).length →
    (kids (M.take b) x).take q = (kids M y).take q

theorem ActivePath.ZeroNode.inner (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (pivot : HighPivot M rk (a+z') (kids (M.take b) (x+z')) Q E)
    (first : FirstHigh M (a+z')) :
    InnerStart M (x+z') b (a+z') (u-z') := by
  have := f.before
  have := f.len
  have := f.size
  have := f.gap.size
  have more := cur.more hs f.gap (by omega) first
  obtain ⟨q,A,D,F,up,old,row⟩ := cur.row hs hv f bound more
  have left : kids (M.take b) (x+z') =
      A.map (valuation (M.take b)).o ++ (valuation (M.take b)).o (x+q)::D.map (valuation (M.take b)).o := by
    rw [Divergence.kids,row.left,List.map_append,List.map_cons]
  have right : kids M (a+z') =
      A.map (valuation (M.take b)).o ++ (valuation M).o (a+q)::F.map (valuation M).o := by
    rw [Divergence.kids,row.right,List.map_append,List.map_cons,row.same]
  have big := pivot.tall_slot left right
  obtain ⟨parent,mem⟩ := cur.mem
  have seen : x+q ∈ CL (M.take b) (x+z') := by simp [row.left]
  have gt : succ ((valuation (M.take b)).v (x+z')) < lev ((valuation (M.take b)).o (x+q)) := by
    have ot := (hv _ f.size).1.1.ot_v _ (mem_children (cl_mem_children mem)).2
    rw [← cur.bridge.same] at big
    obtain ⟨W,eq,le⟩ := big
    rw [eq,← add_one_eq_succ ot]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le le)
  have top := (high_in_prefix hs hv safe f.size mem cur.left.here seen gt).2.1
  refine ⟨by omega,by omega,by omega,f.size,by omega,cur.left.here,cur.right.here,
    cur.bridge.same,⟨_,mem⟩,?_,?_,?_,?_⟩
  · rw [show x+z'+(u-z')=x+u by omega];exact cur.active
  · rw [show x+z'+(u-z')=x+u by omega]
    exact old_high_branch hs cur.left.here (anc_between cur.active _ (by omega) (by omega)) row.old top
  · rw [show a+z'+(u-z')=a+u by omega]
    apply old_high_branch hs cur.right.here _ row.peer ((e2_of_col (f.gap.same q old)).trans top)
    rw [show a+u-1=a+(u-1) by omega]
    exact (f.gap.same.ancestor (by omega) (by omega : z' ≤ u-1) (f.gap.same.depth (by omega))).mp
      (anc_between cur.active _ (by omega) (by omega))
  intro j hj
  rw [show a+z'+(u-z')=a+u by omega,Divergence.kids,row.peer,List.length_map,List.length_append,
    List.length_map,List.length_singleton] at hj
  rw [left,right,List.take_append_of_le_length (by rw [List.length_map];omega),
    List.take_append_of_le_length (by rw [List.length_map];omega)]

#print axioms ActivePath.ZeroNode.inner
#print axioms HighPivot.tall_slot
#print axioms old_high_branch
#print axioms ActivePath.ZeroNode.more
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
