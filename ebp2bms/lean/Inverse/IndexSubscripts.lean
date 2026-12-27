import Inverse.IndexShield
import Ytosk.V3VAncPos

/-! # All column subscripts in this interval are standard and below epsilon zero -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}

def Tiny (x : T) := isOT x = true ∧ x < E0

theorem zero : Tiny z := ⟨rfl,by decide⟩
theorem unit : Tiny one := ⟨rfl,one_lt_E0⟩

theorem Tiny.plus (h : Tiny x) (g : Tiny y) : Tiny (add x y) := by
  refine ⟨isOT_add h.1 g.1,lt_of_head_lt ?_⟩
  rcases head_add_or x y with he|he <;> rw [he]
  · exact (head_le_self _).trans_lt h.2
  exact (head_le_self _).trans_lt g.2

theorem Tiny.final (h : Tiny x) : Tiny (last x) :=
  ⟨isOT_last h.1,(last_le_head h.1).trans_lt ((head_le_self x).trans_lt h.2)⟩

theorem Tiny.power (h : Tiny x) : Tiny (omega x) :=
  ⟨isOT_omega h.1,by rw [omega_small h.2];exact psi_z_lt_E0 h.2⟩

theorem Tiny.norm (h : Tiny x) : Tiny (sf x) := by rwa [sf_ot h.1]

theorem Tiny.sum {l : List T} (h : ∀ x ∈ l, Tiny x) : Tiny (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => exact zero
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact ((ih fun y hy => h y (by simp [hy])).plus (h x (by simp))).norm

theorem Marks.under (h : Marks M F) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) (hf : F i) (he : entry M 1 i = 0) : Tiny (ρ.o i) := by
  induction i using (measure (rk true)).wf.induction with
  | h i ih =>
    obtain ⟨ho,hv⟩ := hc i hi
    rw [ho,oRhs,hv,vRhs,if_pos he]
    have hg : Tiny (sumN ((children M i).map (cnt M ρ i))) := by
      apply Tiny.sum
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      rw [cnt]; split
      · exact zero
      rename_i hn
      split
      · exact zero
      rename_i hu
      obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
      obtain ⟨hf',he'⟩ := (h.rule hl hp).2 hf
      exact ih j ((hr i hi).2.1 j hj hn hu) hl hf' he'
    rw [← omega_small hg.2]
    exact hg.power.norm

theorem subscript (h : Pure M) (hs : SInv M) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) : Tiny (ρ.v i) := by
  obtain ⟨F,h⟩ := h
  induction i using (measure (rk false)).wf.induction with
  | h i ih =>
    rw [(hc i hi).2,vRhs]
    split
    · exact zero
    rename_i he
    obtain ⟨hp,hu,_⟩ := (hr i hi).2.2 he
    have hb : Tiny (vOpt ρ (par M 1 i)) := by
      cases ep : par M 1 i with
      | none => exact zero
      | some j => exact ih j (hp j ep) ((par_lt M 1 _ _ ep).trans hi)
    split
    · rename_i h2
      refine Tiny.norm (hb.plus ?_)
      cases eu : upg M i with
      | none => exact unit
      | some j => exact (ih j (hu h2 j eu) (upg_lt hi eu)).final
    · refine Tiny.norm (hb.plus (Tiny.power (Tiny.sum ?_)))
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact unit
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      rw [bumpTerm]; split
      · rename_i he'
        obtain ⟨hl,hp'⟩ := mem_children_iff.mp hj
        have hf := (h.rule hl hp').1 (hs.bumpE2 i j hj he') (bump_eq he').2.2
        refine Tiny.power (Tiny.sum ?_)
        intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        obtain ⟨hl',hp''⟩ := mem_children_iff.mp hk
        obtain ⟨hf',he''⟩ := (h.rule hl' hp'').2 hf
        exact h.under hc hr hl' hf' he''
      · exact zero


/-- All subscripts in the output tree are small, including in arguments.
The subterms of a Tiny index are themselves below epsilon zero. -/
def Within : T → Prop
  | z => True
  | psi s b c => Tiny s ∧ Within b ∧ Within c

theorem Within.plus (hx : Within x) (hy : Within y) : Within (add x y) := by
  induction x with
  | z => exact hy
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Within] at hx
      rw [add]; split
      · exact hy
      · exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Within.tail (hx : Within x) : Within (sub x y) := by
  induction x generalizing y with
  | z => exact hx
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Within] at hx
      rw [sub]; split
      · exact hx
      · exact ih hx.2.2

theorem Within.cut (hx : Within x) : Within (Ytosk.cut y x) := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    rw [Within] at hx
    rw [Ytosk.cut]; split
    · trivial
    · exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Within.sp (ha : Tiny a) (hb : Within b) (hx : Within x) : Within (Ytosk.sp a b x) := by
  induction x generalizing b with
  | z => exact ⟨ha,hb,trivial⟩
  | psi s y c _ _ ih =>
    rw [Within] at hx
    have ht : Within (psi s y z) := ⟨hx.1,hx.2.1,trivial⟩
    rw [Ytosk.sp]; split
    · exact ih (hx.2.1.cut.plus ht.tail) hx.2.2
    · exact ih (hb.plus ht) hx.2.2

theorem Within.norm (hx : Within x) : Within (sf x) := by
  induction x with
  | z => exact hx
  | psi a b c _ ib ic =>
    rw [Within] at hx
    rw [sf]
    exact (Within.sp hx.1.norm (b := z) trivial (ib hx.2.1)).plus (ic hx.2.2)

theorem Within.sum {l : List T} (h : ∀ x ∈ l, Within x) : Within (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact ((ih fun y hy => h y (by simp [hy])).plus (h x (by simp))).norm

theorem column (h : Pure M) (hs : SInv M) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) : Within (ρ.o i) := by
  induction i using (measure (rk true)).wf.induction with
  | h i ih =>
    rw [(hc i hi).1,oRhs]
    refine Within.norm ⟨subscript h hs hc hr hi,Within.sum ?_,trivial⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    rw [cnt]; split
    · trivial
    rename_i hn
    split
    · trivial
    rename_i hu
    exact ih j ((hr i hi).2.1 j hj hn hu) (mem_children hj).2

variable {A B : trio.State}

theorem within (h : Pure A.1) : Within (evaluate A.1) := by
  obtain ⟨ρ,rk,hc,hr,he⟩ := evaluate_val A.2.1 A.2.2
  rw [← he]
  apply Within.sum
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  split
  · exact column h (sInv_std A.2.1 A.2.2) hc hr (List.mem_range.mp hj)
  · trivial

def cap := psi z (Om E0) z

theorem value_top : evaluate top.1 = cap := by decide
theorem cap_ot : isOT cap = true := by decide

theorem smaller (h : Pure A.1) : evaluate A.1 < cap := by
  have hw := within h
  have he := val_lt_Om1 (evaluate_val A.2.1 A.2.2)
  cases eq : evaluate A.1 with
  | z => exact z_lt_psi _ _ _
  | psi s b c =>
    rw [eq] at hw he
    have hz : s = z := lt_one_iff.mp ((lt_om_iff.mp he).resolve_left (by simp))
    refine psi_lt_psi.mpr (.inr (.inl ⟨hz,?_⟩))
    cases b with
    | z => exact z_lt_psi _ _ _
    | psi =>
      rw [Within,Within] at hw
      exact psi_lt_psi.mpr (.inl hw.2.1.1.2)

theorem interval_iff : Pure A.1 ↔ ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < cap := by
  refine ⟨fun h B hr => smaller (h.down hr),fun h => ?_⟩
  by_contra hn
  have hh := le_of_not_gt (mt pure_iff.mpr hn)
  have hr : ReflTransGen trio.Rel top A := by
    rcases hh.eq_or_lt with he|he
    · rw [Common.injective he]
    exact (BMRank.rank_lt_iff.mp he).to_reflTransGen
  exact (h top hr).ne value_top

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.subscript
#print axioms Ytosk.Inverse.Index.Shield.column
#print axioms Ytosk.Inverse.Index.Shield.interval_iff
