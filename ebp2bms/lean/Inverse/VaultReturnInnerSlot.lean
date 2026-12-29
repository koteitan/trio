import Inverse.VaultReturnInnerWindow

/-! # Align a changed inner summand at all four cuts -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


structure InnerSlot (M : Mat) (x b y i k a u m : Nat) (e : T) : Prop where
  pos : 0 < m
  inside : m < u
  left : ∃ A, CL (M.take (x+u)) x = A ++ [x+m]
  peer : ∃ A, CL (M.take (y+u)) y = A ++ [y+m]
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
    sh ((valuation (M.take b)).v x) ((valuation M).v a) ((valuation (M.take (y+u))).o (y+m))
  tie : (valuation (M.take (a+u))).o (a+m) = e →
    sh ((valuation (M.take b)).v x) ((valuation M).v a) e = e

theorem InnerWindow.aligned_last (hs : standard M) (hv : Prior M)
    (f : InnerWindow M x b y t) (le : u ≤ t) (long : 1 < u)
    (v : HeartMatch M y a r u) (al : a+u ≤ M.length)
    (rows : ∀ s, 0 < s → s ≤ u → kids (M.take (a+s)) a =
      (kids (M.take (y+s)) y).map (sh ((valuation M).v y) ((valuation M).v a)))
    (he : CL (M.take (a+u)) a = D ++ [c])
    (total : kids (M.take b) x = P ++ w::R) (len : D.length = P.length) :
    ∃ m A A', 0 < m ∧ m < u ∧ c = a+m ∧
      CL (M.take (x+u)) x = A ++ [x+m] ∧ A.length = P.length ∧
      CL (M.take (y+u)) y = A' ++ [y+m] ∧ A'.length = P.length ∧
      w = (valuation (M.take b)).o (x+m) ∧
      (valuation (M.take (a+u))).o c =
        sh ((valuation (M.take b)).v x) ((valuation M).v a) ((valuation (M.take (y+u))).o (y+m)) := by
  have := f.rightLen
  have := f.before
  have := f.len
  have sizes (s) (pos : 0 < s) (lt : s ≤ u) :
      (CL (M.take (a+s)) a).length = (CL (M.take (y+s)) y).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (rows s pos lt)
  have size := sizes u (by omega) le_rfl
  have key := (f.rows u long le).keys x le_rfl (by omega)
  rw [show x+(y-x) = y by omega] at key
  rw [he,List.length_append,List.length_singleton,key,List.length_map] at size
  rcases nil_or_snoc (CL (M.take (x+u)) x) with e|⟨A,d,e⟩
  · simp [e] at size
  have mem := cl_mem_children (show d ∈ CL (M.take (x+u)) x by simp [e])
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (mem_children mem).1.le
  rw [e,List.map_append,List.map_singleton,show x+m+(y-x) = y+m by omega] at key
  obtain ⟨m',pos,lt,eq,eq'⟩ := v.last_slot hs hv (by omega) al sizes key he
  have em : m' = m := by omega
  subst m'
  rw [e,List.length_append,List.length_singleton] at size
  have same := rows u (by omega) le_rfl
  rw [Divergence.kids,Divergence.kids,he,key,List.map_append,List.map_singleton,
    List.map_append,List.map_singleton,List.map_append,List.map_singleton] at same
  obtain ⟨S,eq⟩ := short_cl hs hv (by omega : x+u ≤ b) f.size.le x
  rw [Divergence.kids,eq,e,List.append_assoc,List.singleton_append,List.map_append,List.map_cons] at total
  refine ⟨m,A,_,pos,lt,eq',e,by omega,key,by rw [List.length_map];omega,
    (prefix_slot total (by simp;omega)).2.symm,?_⟩
  rw [f.same]
  simpa using congrArg List.getLast? same

theorem InnerOld.align (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true y < rk true n)
    (start : InnerWindow M x b y t) (le : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w)
    (v : InnerEnd M y i a r u P)
    (old : InnerOld M a u P w) :
    ∃ m e, InnerSlot M x b y i k a u m e := by
  have := start.rightLen
  have := last.heart.before
  have il : i+u < M.length := by have := v.size;omega
  have al := old.size
  obtain ⟨R,z',e,S,er,len,slot,low,high,inc,tall⟩ := old.slot
  obtain ⟨T',full⟩ := (last.path.move last.toVisit).sublist
  rw [full,slot,List.append_assoc,List.append_assoc,List.cons_append] at front
  obtain ⟨m,A,A',pos,inside,rfl,ea,la,eb,lb,term,copy⟩ := start.aligned_last H.std hv le v.long
    v.finish al.le v.rows er front (by simp)
  rw [List.length_map] at la lb
  obtain ⟨_,ea',stable,_⟩ := extend H.std hv al.le er
  have sizes (t) (pos : 0 < t) (le : t ≤ u) :
      (CL (M.take (i+t)) i).length = (CL (M.take (y+t)) y).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (v.prior t pos le)
  have count := sizes u v.pos le_rfl
  rw [eb,List.length_append,List.length_singleton] at count
  rcases nil_or_snoc (CL (M.take (i+u)) i) with nil|⟨D,z',ed⟩
  · simp [nil] at count
  obtain ⟨m',_,_,same,rfl⟩ := v.start.last_slot H.std hv (by omega) il.le sizes eb ed
  obtain rfl : m = m' := by omega
  rw [ed,List.length_append,List.length_singleton] at count
  obtain ⟨_,ed',_⟩ := extend H.std hv il.le ed
  have sm := last.path.rank.trans_lt hr
  have before := last.toVisit.after h hh sm ed' (by omega)
  refine ⟨m,e,pos,inside,⟨_,ea⟩,⟨_,eb⟩,⟨_,ed⟩,⟨_,er⟩,by simp [ed'],by simp [ea'],before,term,tall,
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
  rw [start.same]
  have old := congrArg (List.take (R.length+1)) slot
  rw [List.take_append_of_le_length strict,take_slot (by simp)] at old
  have fixed := congrArg (List.take (R.length+1)) fix
  rw [← List.map_take,old,List.map_append,List.map_cons] at fixed
  exact (prefix_slot fixed (by simp)).2




#print axioms InnerOld.align
#print axioms InnerWindow.aligned_last
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
