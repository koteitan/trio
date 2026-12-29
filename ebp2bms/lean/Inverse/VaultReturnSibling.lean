import Inverse.VaultReturnTree
import Ytosk.V3ReturnSibling

/-! # Comparison of siblings by cutting the left block

A reference to an earlier column cannot change as a suffix is appended.
This uses validity only for proper prefixes, including when appending
the final column. -/
namespace Ytosk.Inverse.Extension.Walk
open T Forest V3Main.SeedPF ACpF AT0 ReturnTree
open Principal (standard)
variable {M : Mat} {p i j k d u a b : Nat} {rk : Bool → Nat → Nat} {x y : T}

theorem read_step (H : Data M p) (ha : a < p) (hb : b < a)
    (he : par M 1 a = some b ∨ upg M a = some b) :
    (valuation M).v b = (valuation (M.take p)).v b := by
  apply (H.agree (hb.trans ha)).2
  intro hc
  have I := H.inv
  have ht := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl (hb.trans ha)
  rcases he with h|h
  · exact ht.2.2 _ ha h
  obtain ⟨_,_,_,_,h'|⟨han,_⟩⟩ := upg_spec h
  · omega
  exact no_anc_upg H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab ht (hb.trans ha) h han hb

theorem read_prefix (hs : standard M) (hv : Prior M) (ha : a < u) (hb : b < a)
    (hu : u ≤ M.length) (he : par (M.take u) 1 a = some b ∨ upg (M.take u) a = some b) :
    (valuation (M.take u)).v b = (valuation M).v b := by
  suffices ∀ n, u ≤ n → n ≤ M.length →
      (valuation (M.take u)).v b = (valuation (M.take n)).v b by
    simpa using this M.length hu le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ n hn ih =>
    intro hlen
    have ht : (M.take (n+1)).take n = M.take n := by
      rw [List.take_take,min_eq_left (by omega)]
    have H : Data (M.take (n+1)) n :=
      ⟨Sibling.take hs,by rw [List.length_take];omega,by rw [ht];exact (hv _ (by omega)).1.1⟩
    have hr : par (M.take (n+1)) 1 a = some b ∨ upg (M.take (n+1)) a = some b := by
      rcases he with he|he
      · left
        rw [par_take M 1 a (by omega),← par_take M 1 a ha]
        exact he
      · right
        obtain ⟨hl,he⟩ := upg_of_take he
        rw [upg_take M (by omega),he]
    rw [read_step H (by omega) hb hr,ht]
    exact ih (by omega)

/-- Transport through any insertion preserving columns and parents. -/
theorem insert_eq (hs : standard M) (hv : Prior M) (hu : u ≤ M.length)
    (h : ReturnTree.Insert (M.take u) M d k) (hd : d ≤ a) (ha : a < u) :
    (valuation (M.take u)).o a = (valuation M).o (a+k) ∧
    (valuation (M.take u)).v a = (valuation M).v (a+k) := by
  have ht := Sibling.take (i:=u) hs
  obtain ⟨r,hr⟩ := rk_std ht.1 ht.2
  rw [show a+k = shk d k a from (if_pos hd).symm]
  apply h.values (consistent ht.1 ht.2) (consistent hs.1 hs.2) hr _ hd
    (by rw [List.length_take];omega)
  intro x hx hxl y hy he
  rw [List.length_take] at hxl
  exact read_prefix hs hv (by omega) (by omega) hu he

theorem repeated_eq (hs : standard M) (hv : Prior M) (hd : d ∈ children M i)
    (hj : j ∈ children M i) (hlt : d < j) (he : EqBlock M d j (M.length-j)) :
    (valuation M).o j = (valuation (M.take (d+(M.length-j)))).o d ∧
    (valuation M).v j = (valuation (M.take (d+(M.length-j)))).v d := by
  have := (mem_children hj).2
  have hh := insert_eq hs hv (by omega) (overlap_insert hd hj hlt he) le_rfl (by omega)
  rw [show d+(j-d) = j by omega] at hh
  exact ⟨hh.1.symm,hh.2.symm⟩

theorem prior_v_le (hs : standard M) (hv : Prior M) (hi : i < u) (hu : u ≤ p)
    (hp : p < M.length) : (valuation (M.take u)).v i ≤ (valuation (M.take p)).v i := by
  induction p, hu using Nat.le_induction with
  | base => exact le_rfl
  | succ p h ih =>
    have he : (M.take (p+1)).take p = M.take p := by
      rw [List.take_take,min_eq_left (by omega)]
    have ht : Truncation.Outputs ((M.take (p+1)).take p) := by
      rw [he]
      exact (hv p (by omega)).1.1.ot_o
    have hl : p+1 = (M.take (p+1)).length := by rw [List.length_take]; omega
    have hh := (Truncation.erase (Sibling.take hs) hl (hv _ hp).1.1 ht).2 i (by omega)
    rw [he] at hh
    exact (ih (by omega)).trans hh.2

theorem repeated_v (H : Data M p) (hv : Prior M) (hd : d ∈ children M i)
    (hj : j ∈ children M i) (hlt : d < j) (he : EqBlock M d j (M.length-j))
    (hfix : ¬ ChgX M p false d) : (valuation M).v j ≤ (valuation M).v d := by
  have := (mem_children hj).2
  have := H.len
  rw [(repeated_eq H.std hv hd hj hlt he).2,(H.agree (by omega : d < p)).2 hfix]
  exact prior_v_le H.std hv (by omega) (by omega) (by omega)

theorem repeated_o (H : Data M p) (hv : Prior M) (hlt : d < j) (he : EqBlock M d j (M.length-j))
    (hd : d ∈ CL M i) (hj : j ∈ CL M i) (hp : j ∈ CL (M.take p) i) :
    (valuation M).o j ≤ (valuation M).o d := by
  have hl := (mem_children (cl_mem_children hj)).2
  have := H.len
  have off := H.unchanged (H.old hd hj hlt) hp hlt
  have eq := repeated_eq H.std hv (cl_mem_children hd) (cl_mem_children hj) hlt he
  rw [eq.1,(H.agree (by omega : d < p)).1 off]
  exact prior_le H.std hv (by omega) (by omega) (by omega)

/-- Only a mismatch within the suffix remains. -/
def OtherTies (M : Mat) (p i : Nat) :=
  ∀ A d j C, CL M i = A ++ d::j::C → j < p → C.length ≤ 1 → j ∈ CL (M.take p) i →
    ChgX M p true j → (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j →
    (valuation M).v d = (valuation M).v j → upg M j ≠ some (j+1) → CL M j ≠ [] →
    ¬ EqBlock M d j (M.length-j) →
    ∀ y w, (valuation M).o j = psi ((valuation M).v j) y z →
      (valuation M).o d = psi ((valuation M).v d) w z → y ≤ w

theorem ties_of_other (H : Data M p) (hv : Prior M) (h : OtherTies M p i) :
    Ties M p i := by
  intro A d j C he hj hC hp hc hu hcol heq hn hne y w hy hw
  by_cases hr : EqBlock M d j (M.length-j)
  · have hdj := (sib_order (cl_sorted _ _) he).2 j List.mem_cons_self
    have ho := repeated_o H hv hdj hr (by simp [he] : d ∈ CL M i) (by simp [he]) hp
    rw [hy,hw] at ho
    exact le_of_not_gt (fun hlt => ho.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨heq,hlt⟩)))
  exact h A d j C he hj hC hp hc hu hcol heq hn hne hr y w hy hw

structure Neighbors (M : Mat) (m d j : Nat) : Prop where
  left : d ∈ children M m
  right : j ∈ children M m
  lt : d < j
  next : ∀ e ∈ children M m, d < e → j ≤ e
  same : col M d = col M j
  above : entry M 1 m < entry M 1 j
  last : entry M 2 j = 1

theorem Neighbors.propagate (H : Data M p) (h : Neighbors M i d j) (hj : j < p)
    (hc : ChgX M p false d) : ChgX M p false j ∧ upg M (j-1) = some j := by
  have hdi := (mem_children_iff.mp h.left).2
  have hji := (mem_children_iff.mp h.right).2
  have hdj := h.lt
  have hn : ¬ Anc0 M d (p-1) := by
    intro ha
    have := (anc0_par (anc_between ha j hdj.le (by omega)) hdj.ne hji).le
    have := (mem_children h.left).1
    omega
  have I := H.inv
  obtain ⟨b,hn',hb,hu,hc'⟩ := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).2
    d (by omega) (Anc0.refl d) hn
  obtain ⟨m,_,hm,hcol,_⟩ := upg_spec hu
  have he0 : entry M 0 b = entry M 0 m + 1 := congrArg Prod.fst hcol
  have := H.len
  obtain ⟨k,hk⟩ := par0_some_of (M:=M) (par_lt _ _ _ _ hm) (by omega)
  obtain ⟨hle,rfl⟩ := next_parent hdi hji hdj hn' hk
  have hge := h.next b (mem_children_iff.mpr ⟨by omega,hk⟩) hn'.1
  obtain rfl := le_antisymm hle hge
  exact ⟨hc',hu⟩

theorem Neighbors.old (h : Neighbors M i d j) (hj : j < p) :
    Neighbors (M.take p) i d j := by
  have hd := h.lt.trans hj
  have hi := (mem_children h.left).1.trans hd
  refine ⟨?_,?_,h.lt,?_,?_,?_,?_⟩
  · rw [children_take];exact List.mem_filter.mpr ⟨h.left,decide_eq_true hd⟩
  · rw [children_take];exact List.mem_filter.mpr ⟨h.right,decide_eq_true hj⟩
  · intro e he
    rw [children_take] at he
    exact h.next e (List.mem_filter.mp he).1
  · rw [col_take _ hd,col_take _ hj,h.same]
  · rw [entry_take _ _ hi,entry_take _ _ hj];exact h.above
  · rw [entry_take _ _ hj];exact h.last


theorem Neighbors.final (h : Neighbors M i d j) (hj : j+1 = M.length) : EqBlock M d j (M.length-j) := by
  intro t ht
  obtain rfl : t = 0 := by omega
  exact h.same

/-- A right subscript crossing the *old* left subscript cannot be
a repeated suffix, even if the left value changes. -/
theorem crossing (H : Data M p) (hv : Prior M) (h : Neighbors M i d j)
    (hc : (valuation (M.take p)).v d < (valuation M).v j) :
    j < p ∧ ¬ EqBlock M d j (M.length-j) := by
  have := H.len
  have := (mem_children h.right).2
  have := h.lt
  have hn : ¬ EqBlock M d j (M.length-j) := by
    intro hr
    rw [(repeated_eq H.std hv h.left h.right h.lt hr).2] at hc
    exact hc.not_ge (prior_v_le H.std hv (by omega) (by omega) (by omega))
  exact ⟨by by_contra! hh;exact hn (h.final (by omega)),hn⟩

/-- The two residual comparisons have different inputs. The first
concerns a strict increase past the old left value. The second only
needs a lower bound for a left subscript that changed. -/
def OtherTwins (M : Mat) (p : Nat) :=
  ∀ i d j, Neighbors M i d j →
    (j < p → ChgX M p false j ∧ topped (M.take p) j = true) →
    ((j < p ∧ ¬ EqBlock M d j (M.length-j) ∧ (valuation (M.take p)).v d < (valuation M).v j) ∨
     (ChgX M p false d ∧ (j < p → upg M (j-1) = some j) ∧
       (valuation M).v j ≤ (valuation (M.take p)).v d ∧
       (valuation M).v d < (valuation (M.take p)).v d)) →
    (valuation M).v j ≤ (valuation M).v d

theorem twins_of_other (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p)))
    (h : OtherTwins M p) : Twins M (valuation M) := by
  intro i d j hd hj hdj hnext he ha hb
  have nn : Neighbors M i d j := ⟨hd,hj,hdj,hnext,he,ha,hb⟩
  have hl := H.len
  have hjl := (mem_children hj).2
  by_cases hc : j < p ∧ ¬ ChgX M p false j
  · obtain ⟨hlt,hc⟩ := hc
    have off : ¬ ChgX M p false d := fun he => hc (nn.propagate H hlt he).1
    rw [(H.agree hlt).2 hc,(H.agree (hdj.trans hlt)).2 off]
    have n := nn.old hlt
    exact ht i d j n.left n.right hdj n.next n.same n.above n.last
  have hf := h _ _ _ nn (by
    intro hlt
    have hch := of_not_not (fun hh => hc ⟨hlt,hh⟩)
    have I := H.inv
    exact ⟨hch,((chg_struct hl I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hch).1 rfl hlt).1⟩)
  rcases lt_or_ge ((valuation (M.take p)).v d) ((valuation M).v j) with hh|hh
  · obtain ⟨hlt,hn⟩ := crossing H hv nn hh
    exact hf (.inl ⟨hlt,hn,hh⟩)
  rcases lt_or_ge ((valuation M).v d) ((valuation (M.take p)).v d) with hfall|hle
  · have hch := of_not_not (fun he => hfall.ne ((H.agree (by omega : d < p)).2 he))
    exact hf (.inr ⟨hch,fun hlt => (nn.propagate H hlt hch).2,hh,hfall⟩)
  exact hh.trans hle

/-- For calls already below the current rank, the fall alternative
is impossible. Only a crossing on a genuinely different suffix requires
a new upper bound. -/
def NoCross (M : Mat) (p : Nat) :=
  ∀ i d j, Neighbors M i d j → j < p → ChgX M p false j →
    topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation M).v j ≤ (valuation (M.take p)).v d

theorem old_bound (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (test : NoCross M p)
    (h : Neighbors M i d j) : (valuation M).v j ≤ (valuation (M.take p)).v d := by
  by_contra! hh
  obtain ⟨hj,hn⟩ := crossing H hv h hh
  apply hh.not_ge
  by_cases hc : ChgX M p false j
  · have I := H.inv
    have ht' := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hj
    exact test _ _ _ h hj hc ht'.1 hn
  rw [(H.agree hj).2 hc]
  have h' := h.old hj
  exact ht i d j h'.left h'.right h'.lt h'.next h'.same h'.above h'.last

/-- Only the left subscript needs to be below the current rank.
Intervening siblings can all be compared in the shorter matrix. -/
theorem ranked_twins (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (test : NoCross M p)
    (h : Ready M (valuation M) rk a) (hh : Earlier M (valuation M) rk a)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (hdj : d < j)
    (h₁ : entry M 1 i < entry M 1 j) (h₂ : entry M 2 j = 1)
    (hl : rk false d < rk true a) : (valuation M).v j ≤ (valuation M).v d := by
  let L := (children M i).filter (fun e => decide (e < j))
  have hm : d ∈ L := List.mem_filter.mpr ⟨hd,decide_eq_true hdj⟩
  obtain ⟨A,k,hk⟩ := (AT0.nil_or_snoc L).resolve_left (List.ne_nil_of_mem hm)
  have hs : L.Pairwise (· < ·) := (children_sorted M i).filter _
  have hkl : k ∈ L := by simp [hk]
  have hkm := (List.mem_filter.mp hkl).1
  have hkj : k < j := of_decide_eq_true (List.mem_filter.mp hkl).2
  have last (e) (he : e ∈ L) : e ≤ k := by
    rw [hk] at hs he
    rcases List.mem_append.mp he with hm|hm
    · exact ((List.pairwise_append.mp hs).2.2 _ hm k (by simp)).le
    exact (List.mem_singleton.mp hm).le
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have he := t_child_col X (mem_children_iff.mp hj).2 (mem_children hj).2 h₂ h₁ hkm hkj.le
  have bound := old_bound H hv ht test (i:=i) (d:=k) (j:=j)
    ⟨hkm,hj,hkj,fun e he' he'' => le_of_not_gt (fun h' =>
      he''.not_ge (last e (List.mem_filter.mpr ⟨he',decide_eq_true h'⟩))),he,h₁,h₂⟩
  have := H.len
  have := (mem_children hj).2
  apply le_trans _ ((grow H h hh (by omega : d < p)).2 hl)
  apply bound.trans
  rcases (last d hm).eq_or_lt with rfl|hdk
  · exact le_rfl
  have hT := Sibling.take (i:=p) H.std
  have hi := (mem_children hd).1
  have hkm' : k ∈ children (M.take p) i := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨hkm,decide_eq_true (by omega)⟩
  have hd' : d ∈ children (M.take p) i := by
    rw [children_take]
    exact List.mem_filter.mpr ⟨hd,decide_eq_true (by omega)⟩
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
  apply twins_le (sInvXJ_std hT.1 hT.2).1 ht hd' hkm' hdk
  · rw [entry_take _ _ (by omega),entry_take _ _ (by omega),he.2.1]
    exact h₁
  · rw [entry_take _ _ (by omega),he.2.2,h₂]

def SiblingChecks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  OtherTwins M p ∧ ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i →
    OtherTies M p i ∧ OtherReturns M p i rk

theorem sibling_holds (tw : Twins M (valuation M))
    (checks : ∀ rk i, Ready M (valuation M) rk i → Earlier M (valuation M) rk i →
      OtherTies M p i ∧ OtherReturns M p i rk)
    (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk i) :
    Holds M (valuation M) i := by
  suffices ∀ n j, rk true j = n → Ready M (valuation M) rk j → Holds M (valuation M) j from
    this _ i rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj h'
    have hh : Earlier M (valuation M) rk j := by
      intro d hd hl
      exact (ih _ (hl.trans_eq hj) d rfl ⟨h'.cons,h'.rank,hd,
        fun e he hlt => h'.sub e he (hlt.trans hl),fun e he hlt => h'.out e he (hlt.trans hl)⟩).1
    obtain ⟨hp,hb⟩ := checks rk j h' hh
    exact holds H h' (hv _ (by have := H.len;omega)) hh (pairs H h' hh tw (ties_of_other H hv hp))
      (clear_of_returns H h' hh tw (bound_of_prefix H hv h' hh hb))


/-- Prove the two properties together, so that comparison at length n+1
can use both at all smaller lengths. -/
theorem sibling_induction (checks : SiblingChecks) (hs : standard M) :
    Valid M ∧ Twins M (valuation M) := by
  suffices ∀ n N, standard N → N.length = n → Valid N ∧ Twins N (valuation N) from this _ _ hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN hn
    have prev (l) (hl : l < N.length) :=
      ih l (by omega) (N.take l) (Sibling.take hN) (by rw [List.length_take];omega)
    have hv : Prior N := fun l hl => (prev l hl).1
    cases n with
    | zero =>
      refine ⟨⟨⟨⟨fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩,
        fun i hi => by omega⟩,fun i => outside (by omega)⟩,?_⟩
      intro i d j hd
      have := (mem_children hd).2
      omega
    | succ p =>
      have H : Data N p := ⟨hN,hn.symm,(hv p (by omega)).1.1⟩
      have old := (prev p (by omega)).2
      obtain ⟨ht,rest⟩ := checks N p H hv old
      have tw := twins_of_other H hv old ht
      obtain ⟨r,hr⟩ := rk_std hN.1 hN.2
      have hc := consistent hN.1 hN.2
      have hg := ready_induction hc hr (fun _ h => parent h (sibling_holds tw rest H hv h))
      refine ⟨⟨hg,fun j => ?_⟩,tw⟩
      by_cases hj : j < N.length
      · exact sibling_holds tw rest H hv (rk:=r) ⟨hc,hr,hj,
          fun d hd _ => hg.1.ot_v _ hd,fun d hd _ => hg.1.ot_o _ hd⟩
      exact outside hj

theorem complete_of_sibling_checks (checks : SiblingChecks) : Complete :=
  Vault.Sweep.complete_of_order (fun _ hs => (sibling_induction checks hs).2)
    (fun _ hs => (sibling_induction checks hs).1.1.1)

#print axioms read_prefix
#print axioms repeated_eq
#print axioms repeated_o
#print axioms repeated_v
#print axioms crossing
#print axioms ranked_twins
#print axioms twins_of_other
#print axioms complete_of_sibling_checks
end Ytosk.Inverse.Extension.Walk
