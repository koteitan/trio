import Inverse.VaultReturnRelay

/-! # A changed right subscript whose bumps are leaves

After adding a column the only change possible here is a new final
bump. If the left bumps are also leaves, subtree order forces the
entire right suffix to occur on the left.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Relay
open T Forest V3Main.SeedPF ACpF
open Principal (standard)
variable {M : Mat} {d i j p n k c : Nat} {rk : Bool → Nat → Nat} {ρ : Valn}

def Flat (M : Mat) (j : Nat) :=
  ∀ c ∈ children M j, col M c = bump M j → children M c = []

theorem new_bump (H : Data M p) (hj : j < p) (h₂ : entry M 2 j = 1)
    (hc : ChgX M p false j) (hf : Flat M j) :
    p ∈ children M j ∧ col M p = bump M j := by
  have I := H.inv
  cases hc with
  | supg hu =>
    obtain ⟨u,he⟩ := Option.ne_none_iff_exists'.mp hu
    exact ((upg_e12 he).2 h₂).elim
  | snb _ _ hm hb => exact ⟨hm,hb⟩
  | vpar _ hp h =>
    have ht := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab h).1 rfl
      ((par_lt _ _ _ _ hp).trans hj)
    exact (ht.2.2 _ hj hp).elim
  | vupg _ he => omega
  | vbump _ _ hm hb hk =>
    rw [hf _ hm hb] at hk
    contradiction

theorem flat_suffix (H : Data M p) (hj : j < p) (h₂ : entry M 2 j = 1)
    (hc : ChgX M p false j) (hf : Flat M j)
    (hu : j < k) (hk : k < M.length) : col M k = bump M j := by
  obtain ⟨hp,he⟩ := new_bump H hj h₂ hc hf
  have I := H.inv
  have all := Ytosk.all_bump_of_last I.r0p I.z2 I.sibDec I.z1c h₂
    (children_split_x H.len hp) he
  have := H.len
  have ha := anc_between (anc0_of_child hp) k hu.le (by omega)
  obtain ⟨u,hm,huk⟩ := child_toward ha hu.ne hk
  rw [anc0_leaf (hf _ hm (all _ hm)) huk]
  exact all _ hm

/-- A step within the subtree, immediately after its root or one
of its leaf children, must lead to another child. -/
theorem next_child (hl : k+1 < M.length) (h : entry M 0 d < entry M 0 (k+1))
    (hp : k = d ∨ (k ∈ children M d ∧ children M k = [])) :
    k+1 ∈ children M d := by
  rcases hp with rfl|⟨hm,he⟩
  · exact mem_children_iff.mpr ⟨hl,par0_next h⟩
  have ha := anc0_next (anc0_of_child hm) h
  have := (mem_children hm).1
  obtain ⟨u,hu,huk⟩ := child_toward ha (by omega) hl
  have hle := huk.le
  rcases lt_trichotomy u k with h|rfl|h
  · exact (not_anc_sib hu hm h.ne (anc_between huk k h.le (by omega))).elim
  · have := anc0_leaf he huk
    omega
  rwa [show k+1 = u by omega]

def afterCol (M : Mat) (d k : Nat) :=
  (M.drop (k+1)).takeWhile (fun q => decide (entry M 0 d < q.1))

theorem bump_step {u : Nat} (hs : standard M) (nn : Neighbors M i d j)
    (h : seqLtB (afterCol M d k) (afterCol M j u) = false)
    (hu : u+1 < M.length) (he : col M (u+1) = bump M j)
    (hp : k = d ∨ (k ∈ children M d ∧ children M k = [])) :
    k+1 ∈ children M d ∧ col M (k+1) = bump M d ∧
    col M (k+1) = col M (u+1) ∧
    seqLtB (afterCol M d (k+1)) (afterCol M j (u+1)) = false := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have h₀ : entry M 0 d = entry M 0 j := congrArg Prod.fst nn.same
  have h₁ : entry M 1 d = entry M 1 j := congrArg (fun q => q.2.1) nn.same
  have h₂ : entry M 2 d = 1 := (congrArg (fun q => q.2.2) nn.same).trans nn.last
  have heq : bump M j = bump M d := by simp [bump,h₀,h₁]
  have hr : afterCol M j u = bump M d :: afterCol M j (u+1) := by
    unfold afterCol
    rw [List.drop_eq_getElem_cons hu, ← col_getElem' hu, he,List.takeWhile_cons]
    simp [bump,h₀,h₁]
  rw [hr] at h
  unfold afterCol at h
  rcases tw_drop M (k+1) (fun q => decide (entry M 0 d < q.1)) with hz|⟨hl,ht,htw⟩
  · rw [hz] at h
    simp [seqLtB] at h
  rw [htw] at h
  have hc := next_child hl (by simpa using ht : entry M 0 d < entry M 0 (k+1)) hp
  obtain ⟨hcol,htail⟩ := seqLtB_cons_false h
  have hle := colLtB_false hcol
  have hm : col M (k+1) = bump M d := by
    have := X.r0p _ _ (mem_children_iff.mp hc).2
    have := X.loc.2.1 _ _ h₂ hc
    have := X.z2 (k+1)
    rw [entry_col M (k+1)] at hle ⊢
    unfold bump at hle ⊢
    simp only [Prod.mk.injEq] at hle ⊢
    omega
  exact ⟨hc,hm,hm.trans (he.trans heq).symm,htail hm⟩

theorem flat_equal (H : Data M p) (nn : Neighbors M i d j) (hj : j < p)
    (hc : ChgX M p false j) (hf : Flat M j) (hl : Flat M d) :
    EqBlock M d j (M.length-j) := by
  intro t ht
  suffices col M (d+t) = col M (j+t) ∧
      (d+t = d ∨ (d+t ∈ children M d ∧ children M (d+t) = [])) ∧
      seqLtB (afterCol M d (d+t)) (afterCol M j (j+t)) = false from this.1
  induction t with
  | zero => exact ⟨nn.same, .inl rfl, (seqLtB_cons_false (raw_order H.std nn)).2 nn.same⟩
  | succ t ih =>
    obtain ⟨_,hp,h⟩ := ih (by omega)
    obtain ⟨hm,he,heq,htail⟩ := bump_step H.std nn h (by omega)
      (flat_suffix H hj nn.last hc hf (by omega) (by omega)) hp
    exact ⟨heq,.inr ⟨hm,hl _ hm he⟩,htail⟩

theorem dominates_empty {A B : List (List T)}
    (ha : ∃ r ∈ A, r ≠ []) (hb : ∀ r ∈ B, r = []) : Dominates A B := by
  induction A generalizing B with
  | nil => simp at ha
  | cons r a ih =>
    right
    by_cases hr : r = []
    · subst r
      cases B with
      | nil => exact ⟨[],[],a,[],rfl,rfl,by simp⟩
      | cons s b =>
        obtain rfl := hb s (by simp)
        have ha' : ∃ r ∈ a, r ≠ [] := by
          obtain ⟨r,hm,hne⟩ := ha
          exact ⟨r,(List.mem_cons.mp hm).resolve_left hne,hne⟩
        rcases ih (B:=b) ha' (fun t ht => hb t (by simp [ht])) with he|⟨P,x,l,r,h₁,h₂,h₃⟩
        · obtain ⟨r,hm,hne⟩ := ha'
          exact (hne (hb _ (List.mem_cons_of_mem _ (he ▸ hm)))).elim
        exact ⟨[]::P,x,l,r,by rw [h₁];rfl,by rw [h₂];rfl,h₃⟩
    refine ⟨[],r,a,B,rfl,rfl,?_⟩
    intro s hs
    rw [hb s hs]
    cases r with
    | nil => contradiction
    | cons t l => exact ⟨[],t,l,[],rfl,rfl,by simp⟩

theorem old_nonempty (nn : Neighbors M i d j) (hj : j < p) (hn : ¬ Flat M d) :
    ∃ r ∈ blocks (M.take p) ρ d, r ≠ [] := by
  unfold Flat at hn
  push Not at hn
  obtain ⟨c,hc,he,hne⟩ := hn
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hne
  have ha := (anc0_of_child hc).trans (anc0_of_child hk)
  have hdj := nn.lt
  have hck := (mem_children hk).1
  have hkj : k < j := by
    by_contra! h
    exact not_anc_sib nn.left nn.right hdj.ne (anc_between ha j hdj.le h)
  have hkt : k ∈ children (M.take p) c := by
    rw [children_take,List.mem_filter]
    exact ⟨hk,by simp;omega⟩
  refine ⟨_,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩,?_⟩
  · rw [children_take,List.mem_filter]
    exact ⟨hc,by simp;omega⟩
  · rw [decide_eq_true_eq,col_take M (by omega : c < p),bump_take M (by omega : d < p)]
    exact he
  · exact List.ne_nil_of_mem (List.mem_map_of_mem hkt)

theorem flat_bound (H : Data M p) (nn : Neighbors M i d j) (hj : j < p)
    (hc : ChgX M p false j) (hf : Flat M j) (hneq : ¬ EqBlock M d j (M.length-j)) :
    Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j) := by
  apply dominates_empty (old_nonempty nn hj (fun hl => hneq (flat_equal H nn hj hc hf hl)))
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,he⟩ := List.mem_filter.mp hc
  rw [hf c hm (of_decide_eq_true he)]
  rfl

/-- The first grandchild below the first bump has maximal middle entry. -/
structure Front (M : Mat) (j : Nat) : Prop where
  first : j+1 ∈ children M j
  bumpCol : col M (j+1) = bump M j
  grand : j+2 ∈ children M (j+1)

theorem read_next {u v : Nat} (hs : standard M)
    (h : seqLtB (afterCol M d u) (afterCol M j v) = false)
    (hj : entry M 0 j ≤ entry M 0 v)
    (h₀ : entry M 0 u = entry M 0 v) (hm : v+1 ∈ children M v) :
    u+1 ∈ children M u ∧ entry M 1 (v+1) ≤ entry M 1 (u+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have he := X.r0p _ _ (mem_children_iff.mp hm).2
  have hl := (mem_children hm).2
  have hv : entry M 0 j < entry M 0 (v+1) := by omega
  have ht : decide (entry M 0 j < (col M (v+1)).1) = true := by
    exact decide_eq_true hv
  unfold afterCol at h
  rw [List.drop_eq_getElem_cons hl, ← col_getElem' hl, List.takeWhile_cons,if_pos ht] at h
  rcases tw_drop M (u+1) (fun q => decide (entry M 0 d < q.1)) with hz|⟨hu,_,htw⟩
  · rw [hz] at h
    simp [seqLtB] at h
  rw [htw] at h
  have heq := colLtB_false (seqLtB_cons_false h).1
  rw [entry_col M (u+1),entry_col M (v+1)] at heq
  simp only at heq
  have hp := par0_next (by omega : entry M 0 u < entry M 0 (u+1))
  have := X.r0p _ _ hp
  exact ⟨mem_children_iff.mpr ⟨hu,hp⟩,by omega⟩

theorem front_of (hs : standard M) (hc : c ∈ children M j) (he : col M c = bump M j)
    (hk : k ∈ children M c) :
    Front M j ∧ entry M 1 k ≤ entry M 1 (j+2) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have first := first_child hc
  have hgc := first_child hk
  have hle : entry M 1 k ≤ entry M 1 (c+1) := by
    have hl := AQS.sib_colLe X.loc.1 hgc hk (mem_children hk).1
    have := X.r0p _ _ (mem_children_iff.mp hk).2
    have := X.r0p _ _ (mem_children_iff.mp hgc).2
    unfold colLe at hl
    rw [entry_col M k,entry_col M (c+1)] at hl
    simp only at hl
    omega
  clear hk
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rcases Nat.eq_or_lt_of_le (show j+1 ≤ c from (mem_children hc).1) with h|h
    · subst c
      exact ⟨⟨first,he,hgc⟩,hle⟩
    obtain ⟨a,A,B,heq⟩ := pred_split (children_sorted M j) first hc h
    obtain ⟨hlt,ha,_⟩ := split_consec (children_sorted M j) heq
    have hb : col M a = bump M j := by
      have hcol := X.loc.1 j A B a c heq
      have := X.r0p _ _ (mem_children_iff.mp ha).2
      have := X.loc.2.1 _ _ (X.loc.2.2.1 _ _ hc he) ha
      have := X.z2 a
      unfold colLe at hcol
      rw [he,entry_col M a] at hcol
      rw [entry_col M a]
      unfold bump at hcol ⊢
      simp only [Prod.mk.injEq] at hcol ⊢
      omega
    have eq := hb.trans he.symm
    have e : entry M 0 a = entry M 0 c := congrArg Prod.fst eq
    have hseq := (seqLtB_cons_false (S1_std hs.1 j A B a c heq)).2 eq
    obtain ⟨ha',hl⟩ := read_next hs hseq le_rfl e hgc
    exact ih a hlt ha hb ha' (hle.trans hl)

theorem front_left (hs : standard M) (nn : Neighbors M i d j) (hr : Front M j) :
    Front M d ∧ entry M 1 (j+2) ≤ entry M 1 (d+2) := by
  have hseq := (seqLtB_cons_false (raw_order hs nn)).2 nn.same
  obtain ⟨hm,he,eq,ht⟩ := bump_step hs nn hseq (mem_children hr.first).2 hr.bumpCol (.inl rfl)
  have hh := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp hr.first).2
  obtain ⟨hl,h⟩ := read_next hs ht (by omega) (congrArg Prod.fst eq) hr.grand
  exact ⟨⟨hm,he,hl⟩,h⟩

theorem Front.old (hf : Front M d) (nn : Neighbors M i d j) (hj : j < p) :
    Front (M.take p) d ∧ d+2 < p := by
  have hlt := nn.lt
  have hd : d+2 < j := by
    by_contra! h
    have ha := (anc0_of_child hf.first).trans (anc0_of_child hf.grand)
    exact not_anc_sib nn.left nn.right hlt.ne (anc_between ha j hlt.le h)
  refine ⟨⟨?_,?_,?_⟩,by omega⟩
  · rw [children_take,List.mem_filter]
    exact ⟨hf.first,by simp;omega⟩
  · rw [col_take M (by omega : d+1 < p),bump_take M (by omega : d < p)]
    exact hf.bumpCol
  · rw [children_take,List.mem_filter]
    exact ⟨hf.grand,by simp;omega⟩

theorem head_child (hc : c ∈ children M d) : ∃ l, children M d = (d+1)::l := by
  have hm := first_child hc
  have hs := children_sorted M d
  cases he : children M d with
  | nil => rw [he] at hm; contradiction
  | cons a l =>
    have hda := (mem_children (show a ∈ children M d by rw [he];simp)).1
    rw [he] at hs hm
    rcases List.mem_cons.mp hm with heq|ht
    · exact ⟨l,by rw [heq]⟩
    have := (List.pairwise_cons.mp hs).1 _ ht
    omega

theorem Front.blocks_cons (hf : Front M d) (ρ : Valn) :
    ∃ L R, blocks M ρ d = (ρ.o (d+2) :: L) :: R := by
  obtain ⟨l,h⟩ := head_child hf.first
  obtain ⟨a,h'⟩ := head_child hf.grand
  unfold blocks
  rw [h,List.filter_cons, if_pos (decide_eq_true hf.bumpCol), List.map_cons,h',List.map_cons]
  exact ⟨_,_,rfl⟩

theorem first_wins (nn : Neighbors M i d j) (hj : j < p)
    (hf : Front M d)
    (hgt : ∀ c ∈ children M j, col M c = bump M j → ∀ k ∈ children M c,
      (valuation M).o k < (valuation (M.take p)).o (d+2)) :
    Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j) := by
  obtain ⟨L,R,he⟩ := (hf.old nn hj).1.blocks_cons (valuation (M.take p))
  right
  rw [he]
  refine ⟨[],_,_,_,rfl,rfl,?_⟩
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,hb⟩ := List.mem_filter.mp hc
  refine ⟨[],_,_,_,rfl,rfl,?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  exact hgt c hm (of_decide_eq_true hb) k hk

theorem zero_right (H : Data M p) (nn : Neighbors M i d j) (hj : j < p)
    (hf : Front M d) (hz : entry M 1 (j+2) = 0) (hp : entry M 1 (d+2) ≠ 0) :
    Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j) := by
  have hs := Sibling.take (i:=p) H.std
  have hcons := consistent hs.1 hs.2
  obtain ⟨ho,hl⟩ := hf.old nn hj
  have hm := (mem_children ho.grand).2
  have hv := v_ne_z_of_e1 hcons hm (by rwa [entry_take M 1 hl])
  have hpos := lt_of_le_of_ne (z_le _) (Ne.symm hv)
  obtain ⟨a,ha⟩ := o_psi_sub hcons hm
  rw [sf_ot (H.pre.ot_v _ hm)] at ha
  apply first_wins nn hj hf
  intro c hc he k hk
  have hle := (front_of H.std hc he hk).2
  have hk' := (mem_children hk).2
  have cons := consistent H.std.1 H.std.2
  obtain ⟨b,hb⟩ := o_psi_sub cons hk'
  rw [(cons _ hk').2,vRhs,if_pos (show entry M 1 k = 0 by omega)] at hb
  rw [hb,ha]
  exact psi_lt_psi_z_iff.mpr (.inl hpos)

theorem flat_or_front (H : Data M p) (nn : Neighbors M i d j) (hj : j < p)
    (hc : ChgX M p false j) (hneq : ¬ EqBlock M d j (M.length-j)) :
    Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j) ∨
      (Front M d ∧ Front M j ∧ entry M 1 (j+2) ≤ entry M 1 (d+2) ∧
       (entry M 1 (j+2) = 0 → entry M 1 (d+2) = 0)) := by
  by_cases hf : Flat M j
  · exact .inl (flat_bound H nn hj hc hf hneq)
  unfold Flat at hf
  push Not at hf
  obtain ⟨c,hm,he,hn⟩ := hf
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
  have hr := (front_of H.std hm he hk).1
  obtain ⟨hl,hle⟩ := front_left H.std nn hr
  by_cases hz : entry M 1 (j+2) = 0 → entry M 1 (d+2) = 0
  · exact .inr ⟨hl,hr,hle,hz⟩
  push Not at hz
  exact .inl (zero_right H nn hj hl hz.1 hz.2)

#print axioms flat_equal
#print axioms flat_bound
#print axioms front_of
#print axioms flat_or_front
end Ytosk.Inverse.Extension.Walk.Ranked.Relay
