import Inverse.VaultReturnInnerCommon

/-! # The last non-rising child and any later siblings -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem flat_zero (hs : standard M) (bot : entry M 2 i = 0) (mid : entry M 1 k ≤ entry M 1 i) (hk : k ∈ children M i) :
    entry M 2 k = 0 := by
  have ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  by_contra hn
  have hp := (mem_children_iff.mp hk).2
  have he := (J k i hn hp).antisymm mid
  have hb : col M k = bump M i := by
    rw [col_eq_entries,bump,X.r0p _ _ hp,he]
    have := X.z2 k
    rw [show entry M 2 k = 1 by omega]
  have := X.loc.2.2.1 _ _ hk hb
  have := bot
  omega


structure FlatChild (M : Mat) (i k : Nat) : Prop where
  child : k ∈ children M i
  low : entry M 1 k ≤ entry M 1 i
  bot : entry M 2 i = 0

theorem FlatChild.zero (hs : standard M) (f : FlatChild M i k)
    (ch : j ∈ children M i) (le : k ≤ j) : entry M 2 j = 0 :=
  flat_zero hs f.bot ((child_mid hs f.child ch le).trans f.low) ch

theorem FlatChild.bound (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (prev : Before M p rk (rk true i))
    (sm : rk true i < rk true n) (ch : FlatChild M i k) :
    lev ((valuation M).o k) ≤ (valuation M).v i := by
  have bot := ch.zero H.std ch.child le_rfl
  have mem : k ∈ CL M i := List.mem_filter.mpr ⟨ch.child,decide_eq_true (counted_zero bot)⟩
  have kl := (mem_children ch.child).2
  have rk' := (h.rank _ kl).1.trans (rank_at_child h mem)
  rw [(output h hh kl ((rank_at_child h mem).trans sm)).1,lev_psi]
  rcases ch.low.lt_or_eq with low|eq
  · exact (child_below_parent H h hh prev ch.child rk' sm low).le
  exact same_level_bound H h hh prev ch.bot bot eq ch.child rk' sm

theorem FlatChild.prior (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (parent : i ∈ CL (M.take b) q)
    (ch : FlatChild M i k) (kb : k < b) :
    lev ((valuation (M.take b)).o k) ≤ (valuation (M.take b)).v i := by
  obtain ⟨p,rk,H,h,hh,ok⟩ := safe.at_child hs hv bl parent
  have := (mem_children ch.child).1
  have f : FlatChild (M.take b) i k :=
    ⟨by rw [children_take,List.mem_filter];exact ⟨ch.child,decide_eq_true kb⟩,
     by rw [entry_take M 1 kb,entry_take M 1 (by omega)];exact ch.low,
     by rw [entry_take M 2 (by omega),ch.bot]⟩
  have hi := rank_at_child h parent
  exact f.bound H h hh (fun nn lt => (ok rk q h hh).1 nn (lt.trans hi)) hi

theorem FlatChild.last (hs : standard M) (f : FlatChild M i k)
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


structure FlatPair (M : Mat) (x b a r u m l : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  old : l < u
  left : FlatChild M (x+m) (x+l)
  right : FlatChild M (a+m) (a+l)

theorem FlatPair.make (hs : standard M) (g : HeartGap M x a r u)
    (before : x < a) (len : x+u < b) (size : b < M.length)
    (old : l < u) (gd : TRIO.le1 M x (x+m)) (lo : FlatChild M (x+m) (x+l)) :
    FlatPair M x b a r u m l := by
  have := (mem_children lo.child).1
  have := g.same.base g.pos (by omega)
  have := lo.low
  have := lo.bot
  have lm := g.same.middle old
  have mm := g.same.middle (by omega : m < u)
  rw [if_pos gd] at mm
  refine ⟨g,before,len,size,by omega,old,lo,g.same.child_inside hs g.size.le old lo.child,
    by split at lm <;> omega,(e2_of_col (g.same m (by omega))).trans lo.bot⟩

theorem FlatPair.next (hs : standard M) (hv : Prior M)
    (f : FlatPair M x b a r u m l) (y : LevelTail M x b a u m l D F)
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



theorem FlatPair.continue_left (hs : standard M)
    (f : FlatPair M x b a r u m l) (y : LevelTail M x b a u m l D F)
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

theorem FlatPair.suffixPath (hs : standard M) (f : FlatPair M x b a r u z' l)
    (y : LevelTail M x b a u z' l D F) (start : SuffixPath M a u m z') :
    SuffixPath M a u m l := by
  obtain ⟨A,_,er,_⟩ := y.old
  have := f.gap.size
  have := (mem_children (cl_mem_children
    (show a+l ∈ CL (M.take (a+u)) (a+z') by simp [er]))).1
  intro j lt le path
  exact anc0_of_take (anc0_last_child (f.right.last hs er)
    (anc0_to_take (start _ (by omega) le path) le) lt (by rw [List.length_take];omega))







#print axioms FlatChild.prior
#print axioms FlatPair.next
#print axioms FlatPair.make
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
