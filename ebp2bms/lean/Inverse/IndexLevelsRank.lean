import Inverse.IndexLevels

/-! # Strict upper bounds at the tower indices of exbToTrio -/
namespace Ytosk.Inverse.Index.Shield
open T Forest Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}

def bound (n : Nat) := readTerm (twr (n+1))

theorem succ (n : Nat) : bound (n+1) = psi z (bound n) z := rfl
theorem grow (n : Nat) : bound n < bound (n+1) :=
  (read_lt _ _).mpr (lt_psi_self _ (allNil_twr _) .nil)

def Under (n : Nat) (x : T) := Tiny x ∧ x < bound n

theorem Under.raise (hx : Under n x) (h : n ≤ m) : Under m x :=
  ⟨hx.1,hx.2.trans_le (monotone_nat_of_le_succ (fun i => (grow i).le) h)⟩
theorem Under.zero (n : Nat) : Under n z := ⟨Shield.zero,z_lt_psi _ _ _⟩
theorem Under.unit (n : Nat) : Under (n+1) one :=
  ⟨Shield.unit,(show bound 0 < bound (n+1) from strictMono_nat_of_lt_succ grow (by omega))⟩

theorem Under.plus (h : Under n x) (g : Under n y) : Under n (add x y) := by
  refine ⟨h.1.plus g.1,lt_of_head_lt ?_⟩
  rcases head_add_or x y with he|he <;> rw [he]
  · exact (head_le_self _).trans_lt h.2
  exact (head_le_self _).trans_lt g.2

theorem Under.final (h : Under n x) : Under n (last x) :=
  ⟨h.1.final,(last_le_head h.1.1).trans_lt ((head_le_self x).trans_lt h.2)⟩

theorem Under.power (h : Under n x) : Under (n+1) (omega x) :=
  ⟨h.1.power,by rw [omega_small h.1.2,succ];exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,h.2⟩))⟩

theorem Under.norm (h : Under n x) : Under n (sf x) := by rwa [sf_ot h.1.1]

theorem Under.sum {l : List T} (h : ∀ x ∈ l, Under n x) : Under n (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => exact zero _
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact ((ih fun y hy => h y (by simp [hy])).plus (h x (by simp))).norm


theorem Labels.lower (h : Labels M m F f) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) (hf : F i) (he : entry M 1 i = 0) : Under (f i+1) (ρ.o i) := by
  induction i using (measure (rk true)).wf.induction with
  | h i ih =>
    obtain ⟨ho,hv⟩ := hc i hi
    rw [ho,oRhs,hv,vRhs,if_pos he]
    have hg : Under (f i) (sumN ((children M i).map (cnt M ρ i))) := by
      apply Under.sum
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      rw [cnt]; split
      · exact Under.zero _
      rename_i hn
      split
      · exact Under.zero _
      rename_i hu
      obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
      obtain ⟨hf',he'⟩ := (h.rule hl hp).2 hf
      exact (ih j ((hr i hi).2.1 j hj hn hu) hl hf' he').raise (h.down hl hp hf)
    rw [← omega_small hg.1.2]
    exact hg.power.norm

theorem below_index (h : Layer M m) (hs : SInv M) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) : Under (m+2) (ρ.v i) := by
  obtain ⟨F,f,h⟩ := h
  induction i using (measure (rk false)).wf.induction with
  | h i ih =>
    rw [(hc i hi).2,vRhs]
    split
    · exact Under.zero _
    rename_i he
    obtain ⟨hp,hu,_⟩ := (hr i hi).2.2 he
    have hb : Under (m+2) (vOpt ρ (par M 1 i)) := by
      cases ep : par M 1 i with
      | none => exact Under.zero _
      | some j => exact ih j (hp j ep) ((par_lt M 1 _ _ ep).trans hi)
    split
    · rename_i h2
      refine Under.norm (hb.plus ?_)
      cases eu : upg M i with
      | none => exact Under.unit _
      | some j => exact (ih j (hu h2 j eu) (upg_lt hi eu)).final
    · refine Under.norm (hb.plus (Under.power (Under.sum ?_)))
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Under.unit _
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      rw [bumpTerm]; split
      · rename_i he'
        obtain ⟨hl,hp'⟩ := mem_children_iff.mp hj
        have hf := (h.rule hl hp').1 (hs.bumpE2 i j hj he') (bump_eq he').2.2
        refine Under.power (Under.sum ?_)
        intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        obtain ⟨hl',hp''⟩ := mem_children_iff.mp hk
        obtain ⟨hf',he''⟩ := (h.rule hl' hp'').2 hf
        exact (h.lower hc hr hl' hf' he'').raise ((h.down hl' hp'' hf).trans_le (h.le j))
      · exact Under.zero _


def Narrow (m : Nat) : T → Prop
  | z => True
  | psi s b c => Under (m+2) s ∧ Narrow m b ∧ Narrow m c

theorem Narrow.plus (hx : Narrow m x) (hy : Narrow m y) : Narrow m (add x y) := by
  induction x with
  | z => exact hy
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Narrow] at hx
      rw [add]; split
      · exact hy
      · exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Narrow.tail (hx : Narrow m x) : Narrow m (sub x y) := by
  induction x generalizing y with
  | z => exact hx
  | psi a b c _ _ ih =>
    cases y with
    | z => exact hx
    | psi =>
      rw [Narrow] at hx
      rw [sub]; split
      · exact hx
      · exact ih hx.2.2

theorem Narrow.cut (hx : Narrow m x) : Narrow m (Ytosk.cut y x) := by
  induction x with
  | z => exact hx
  | psi a b c _ _ ih =>
    rw [Narrow] at hx
    rw [Ytosk.cut]; split
    · trivial
    · exact ⟨hx.1,hx.2.1,ih hx.2.2⟩

theorem Narrow.sp (ha : Under (m+2) a) (hb : Narrow m b) (hx : Narrow m x) : Narrow m (Ytosk.sp a b x) := by
  induction x generalizing b with
  | z => exact ⟨ha,hb,trivial⟩
  | psi s y c _ _ ih =>
    rw [Narrow] at hx
    have ht : Narrow m (psi s y z) := ⟨hx.1,hx.2.1,trivial⟩
    rw [Ytosk.sp]; split
    · exact ih (hx.2.1.cut.plus ht.tail) hx.2.2
    · exact ih (hb.plus ht) hx.2.2

theorem Narrow.norm (hx : Narrow m x) : Narrow m (sf x) := by
  induction x with
  | z => exact hx
  | psi a b c _ ib ic =>
    rw [Narrow] at hx
    rw [sf]
    exact (Narrow.sp hx.1.norm (b := z) trivial (ib hx.2.1)).plus (ic hx.2.2)

theorem Narrow.sum {l : List T} (h : ∀ x ∈ l, Narrow m x) : Narrow m (sumN l) := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l x ih =>
    rw [sumN_snoc]
    exact ((ih fun y hy => h y (by simp [hy])).plus (h x (by simp))).norm

theorem narrow_column (h : Layer M m) (hs : SInv M) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) : Narrow m (ρ.o i) := by
  induction i using (measure (rk true)).wf.induction with
  | h i ih =>
    rw [(hc i hi).1,oRhs]
    refine Narrow.norm ⟨below_index h hs hc hr hi,Narrow.sum ?_,trivial⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    rw [cnt]; split
    · trivial
    rename_i hn
    split
    · trivial
    rename_i hu
    exact ih j ((hr i hi).2.1 j hj hn hu) (mem_children hj).2



theorem narrow (h : Layer A.1 m) : Narrow m (evaluate A.1) := by
  obtain ⟨ρ,rk,hc,hr,he⟩ := evaluate_val A.2.1 A.2.2
  rw [← he]
  apply Narrow.sum
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  split
  · exact narrow_column h (sInv_std A.2.1 A.2.2) hc hr (List.mem_range.mp hj)
  · trivial

def limit (n : Nat) := psi z (Om (bound (n+2))) z

theorem value_line (n : Nat) : evaluate (line n).1 = limit n := by
  rw [original_line]; exact Index.eval _ (by simp [towerIndex,twr])
theorem limit_ot (n : Nat) : isOT (limit n) = true :=
  (read_ot _).mpr (trioSource (towerIndex n)).2.1

theorem below_limit (h : Layer A.1 m) : evaluate A.1 < limit m := by
  have hw := narrow h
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
      rw [Narrow,Narrow] at hw
      exact psi_lt_psi.mpr (.inl hw.2.1.1.2)


theorem separates (n : Nat) : rank A < rank (line n) ↔
    ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < limit n := by
  refine ⟨fun h B hr => below_limit ((layer_iff.mpr h).down hr),fun h => ?_⟩
  by_contra! hn
  have hr : ReflTransGen trio.Rel (line n) A := by
    rcases hn.eq_or_lt with he|he
    · rw [Common.injective he]
    exact (BMRank.rank_lt_iff.mp he).to_reflTransGen
  exact (h _ hr).ne (value_line n)

theorem earlier_bound (h : rank A ≤ rank (line n)) (ih : Earlier A) :
    rank A ≤ value (limit n) := by
  by_cases he : A.1 = []
  · rw [BMRank.empty he];exact zero_le
  rw [BMRank.eqn _ he]
  apply Ordinal.iSup_le
  intro i
  have hh : trio.Rel (trio.step A i) A := ⟨he,i,rfl⟩
  have hc := BMRank.of_tree (A := trio.step A i) (ih _ (.single hh))
  rw [Order.succ_le_iff,hc.2,BMRank.value_lt hc.1 (limit_ot _)]
  exact below_limit (layer_iff.mpr ((BMRank.decrease hh).trans_le h))

theorem limit_lt (n : Nat) : limit n < cap := by
  rw [← value_line]
  exact smaller (below (BMRank.decrease (show trio.Rel (line n) top from ⟨(by decide : top.1 ≠ []),n+1,rfl⟩)))

theorem exists_line (h : Pure A.1) : ∃ n, rank A ≤ rank (line n) := by
  have hr := pure_iff.mp h
  rw [BMRank.eqn top (by decide),Ordinal.lt_iSup_iff] at hr
  obtain ⟨i,hi⟩ := hr
  cases i with
  | zero =>
    refine ⟨0,(Order.lt_succ_iff.mp hi).trans ?_⟩
    exact (Peel.lex.mpr (Search.lex_iff.mp (by decide : Search.lex (trio.step top 0).1
      (line 0).1 = true))).le
  | succ n => exact ⟨n,Order.lt_succ_iff.mp hi⟩

theorem earlier_cap (h : Pure A.1) (ih : Earlier A) : rank A < value cap := by
  obtain ⟨n,hn⟩ := exists_line h
  exact (earlier_bound hn ih).trans_lt ((BMRank.value_lt (limit_ot n) cap_ot).mpr (limit_lt n))

end Ytosk.Inverse.Index.Shield
#print axioms Ytosk.Inverse.Index.Shield.below_index
#print axioms Ytosk.Inverse.Index.Shield.separates
#print axioms Ytosk.Inverse.Index.Shield.earlier_cap
