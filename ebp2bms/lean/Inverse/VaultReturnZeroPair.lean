import Inverse.VaultReturnSuccOrder

/-! # Last matched bottom-zero children, including strict rises -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure ZeroChild (M : Mat) (i k : Nat) : Prop where
  child : k ∈ children M i
  bot : entry M 2 i = 0
  endZero : entry M 2 k = 0

theorem ZeroChild.zero (hs : standard M) (f : ZeroChild M i k)
    (ch : j ∈ children M i) (le : k ≤ j) : entry M 2 j = 0 := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.z2 j
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r0p _ _ (mem_children_iff.mp f.child).2
  have := X.r1s _ _ (mem_children_iff.mp f.child).2
  have := f.endZero
  have ord := AQS.sib_colLe X.loc.1 f.child ch le
  rw [entry_col M k,entry_col M j] at ord
  simp only [colLe] at ord
  by_cases lo : entry M 1 j ≤ entry M 1 i
  · exact flat_zero hs f.bot lo ch
  omega

theorem ZeroChild.final (hs : standard M)
    (ch : ZeroChild M (x+l) c) (old : c < x+u) :
    ∃ q A, q < u ∧ ZeroChild M (x+l) (x+q) ∧
      CL (M.take (x+u)) (x+l) = A ++ [x+q] := by
  have mem := zero_take ch.child (ch.zero hs ch.child le_rfl) old
  obtain ⟨A,e,ea⟩ := (nil_or_snoc _).resolve_left (List.ne_nil_of_mem mem)
  have order := cl_sorted (M.take (x+u)) (x+l)
  rw [ea] at mem order
  have ce : c ≤ e := by
    rcases List.mem_append.mp mem with h|h
    · exact ((List.pairwise_append.mp order).2.2 _ h _ List.mem_cons_self).le
    rw [List.mem_singleton.mp h]
  have he := cl_mem_children (show e ∈ CL (M.take (x+u)) (x+l) by simp [ea])
  rw [children_take,List.mem_filter] at he
  have := (mem_children he.1).1
  have : e < x+u := of_decide_eq_true he.2
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  exact ⟨q,A,by omega,⟨he.1,ch.bot,ch.zero hs he.1 ce⟩,ea⟩


theorem ZeroChild.last (hs : standard M) (f : ZeroChild M i k)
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


structure ZeroPair (M : Mat) (x b a r u m l : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  old : l < u
  left : ZeroChild M (x+m) (x+l)
  right : ZeroChild M (a+m) (a+l)

theorem ZeroPair.make (hs : standard M) (g : HeartGap M x a r u)
    (before : x < a) (len : x+u < b) (size : b < M.length)
    (old : l < u) (lo : ZeroChild M (x+m) (x+l)) :
    ZeroPair M x b a r u m l := by
  have := (mem_children lo.child).1
  refine ⟨g,before,len,size,by omega,old,lo,g.same.child_inside hs g.size.le old lo.child,
    (e2_of_col (g.same m (by omega))).trans lo.bot,(e2_of_col (g.same l old)).trans lo.endZero⟩

theorem ZeroPair.next (hs : standard M) (hv : Prior M)
    (f : ZeroPair M x b a r u m l) (y : LevelTail M x b a u m l D F)
    (ne : F ≠ []) (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)) :
    Anc0 M (x+l) (x+u) ∨
    ∃ k, x+u ∈ children M (x+m) ∧ entry M 2 (x+u) = 0 ∧
      a+u ∈ children M (a+m) ∧ k ∈ CL M (a+m) ∧ a+u ≤ k ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o k := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have lc : x+l ∈ CL (M.take (x+u)) (x+m) := by simp [ea]
  have rc : a+l ∈ CL (M.take (a+u)) (a+m) := by simp [er]
  have lc' := f.left.child
  have ll := f.old
  obtain ⟨k,R,rfl⟩ := List.exists_cons_of_ne_nil ne
  have mem : k ∈ CL M (a+m) := by simp [ef]
  have child := cl_mem_children mem
  have late : a+u ≤ k := by
    by_contra! early
    have ord := cl_sorted M (a+m)
    rw [ef] at ord
    have zero := f.right.zero hs child
      ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ List.mem_cons_self).le
    have old := zero_take child zero early
    rw [er] at old
    have ord := cl_sorted M (a+m)
    rw [ef,← List.singleton_append (x:=a+l),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)
  have path := anc_between (anc0_of_child child) (a+u) (by omega) late
  have anc := high_ancestor f.gap f.inside path
  obtain ⟨j,hj,sub⟩ := child_toward anc (by omega) (by omega)
  have le : x+l ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc' lt.ne (anc_between sub _ lt.le (by omega))
  have bot := f.left.zero hs hj le
  rcases sub.le.lt_or_eq with lt|e
  · obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+l := by simpa using congrArg List.getLast? (eb.symm.trans ea)
    exact .inl (ex ▸ sub)
  subst j
  have ch : a+u ∈ children M (a+m) := by
    obtain ⟨q,hq,hpath⟩ := child_toward path (by omega) al
    have X := (sInvXJ_std hs.1 hs.2).1
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    have := X.r0p _ _ (mem_children_iff.mp hq).2
    have := f.gap.same.depth f.inside
    have drop := f.gap.drop
    rw [entry_col M (a+u)] at drop
    simp only [TRIO.collt,heartCol] at drop
    obtain rfl : q = a+u := by
      by_contra hn
      have := anc0_e0_lt hpath hn
      omega
    exact hq
  refine .inr ⟨k,hj,bot,ch,mem,late,?_⟩
  obtain ⟨S,es⟩ := short_cl hs hv (by omega : x+u+1 ≤ b) f.size.le (x+m)
  rw [cl_snoc hs hv hj (zero_take hj bot (by omega)),ea,List.append_assoc,
    List.singleton_append,List.append_assoc,List.cons_append,List.nil_append] at es
  have ed' := (List.cons.inj (List.append_cancel_left (ed.symm.trans es))).2
  subst D
  exact head_le (y.tail eq)



theorem ZeroPair.continue_left (hs : standard M)
    (f : ZeroPair M x b a r u m l) (y : LevelTail M x b a u m l D F)
    (active : Anc0 M (x+m) (x+u))
    (eq : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l))
    (empty : F = []) : Anc0 M (x+l) (x+u) := by
  have := f.inside
  have := f.len
  have := f.size
  have no := y.tail eq
  rw [empty,List.map_nil] at no
  have nil : D = [] := by
    cases D with
    | nil => rfl
    | cons d D => exact (no (.inl ⟨_,_,rfl⟩)).elim
  obtain ⟨A,ea,_,ed,_⟩ := y.old
  rw [nil] at ed
  have last := f.left.last hs ed
  have := f.old
  exact anc0_of_take (anc0_last_child last (anc0_to_take active (by omega)) (by omega)
    (by rw [List.length_take];omega))

theorem ZeroPair.suffixPath (hs : standard M) (f : ZeroPair M x b a r u z' l)
    (y : LevelTail M x b a u z' l D F) (start : SuffixPath M a u m z') :
    SuffixPath M a u m l := by
  obtain ⟨A,_,er,_⟩ := y.old
  have := f.gap.size
  have := (mem_children (cl_mem_children
    (show a+l ∈ CL (M.take (a+u)) (a+z') by simp [er]))).1
  intro j lt le path
  exact anc0_of_take (anc0_last_child (f.right.last hs er)
    (anc0_to_take (start _ (by omega) le path) le) lt (by rw [List.length_take];omega))


#print axioms ZeroChild.final
#print axioms ZeroPair.next
#print axioms ZeroPair.make
#print axioms ZeroPair.suffixPath
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
