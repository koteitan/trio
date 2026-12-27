import Inverse.OmegaBound

/-! # Strict separation by the actual expansion matrices of A(omega+1) -/
namespace Ytosk.Inverse.Index.Strip
open T Relation
variable {M P : Mat} {i j k r L p n q d e : Nat} {F : Nat → Prop}
variable {ρ : Valn} {rk : Bool → Nat → Nat} {x y a b c s : T}
open BMRank (rank value Correct)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
variable {A B : trio.State} {f : Nat → Nat} {m : Nat}
open Term (exbOT exbOT_wf)
open Extension (next omegaIndex)
variable {α : exbOT.State}
open OmegaTower (base len spine)
open Levels
open Weak (Form sum_form cons_iff)

theorem point_ot (n : Nat) : isOT (point .row (n+1)) = true :=
  OmegaTower.result_ot 0 n (le_refl 1)

theorem layer_value (n : Nat) : evaluate (layer (n+1)).1 = point .row (n+1) := by
  change evaluate (base (n+1)) = _
  have hs := layer_std (n+1)
  rw [OmegaTower.append] at hs ⊢
  rw [OmegaTower.cap_eval le_rfl le_rfl hs,Nat.sub_self]
  rfl

theorem form_o (hc : Cons M ρ) (hi : i < M.length) : Form (ρ.o i) := by
  rw [(hc _ hi).1,oRhs]
  exact Weak.normal _

def arg (M : Mat) (ρ : Valn) (i : Nat) := sumN ((children M i).map (cnt M ρ i))

theorem column_eq (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (hc : Cons M ρ) (hr : Rk M rk) (hi : i < M.length) :
    ρ.o i = psi (ρ.v i) (spArg (ρ.v i) z (arg M ρ i)) z := by
  have hf : Form (ρ.v i) := by
    apply Form.of_ot
    rcases subscript h hs hJ hc hr hi with hh|hh <;> rw [hh.2]
    · decide
    exact isOT_natT _
  rw [(hc _ hi).1,oRhs,sf,sf,hf.fixed,(sum_form _).fixed,sp_eq_spArg,add_z_right]
  rfl

theorem argument {P : T → Prop} (hz : P z) (hc : Cons M ρ) (hr : Rk M rk)
    (hi : i < M.length) (hh : ∀ j, j < M.length → par M 0 j = some i →
      rk true j < rk true i → P (ρ.o j)) :
    ∀ t ∈ (children M i).map (cnt M ρ i), Form t ∧ P t := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  rw [cnt];split
  · exact ⟨.zero,hz⟩
  rename_i hn
  split
  · exact ⟨.zero,hz⟩
  rename_i hu
  obtain ⟨hl,hp⟩ := mem_children_iff.mp hj
  exact ⟨form_o hc hl,hh j hl hp ((hr _ hi).2.1 j hj hn hu)⟩

def Quiet (M : Mat) (f : Nat → Nat) := ∀ i, i < M.length → f i = 1 → ¬ High M i

variable {u : Mode}

theorem column (h : Track M (m+1) f) (hs : SInvX M) (hJ : RowJ M)
    (hc : Cons M ρ) (hr : Rk M rk) (hi : i < M.length) :
    (u = .tag → Quiet M f) → Below u (m+1) (ρ.o i) ∧ (High M i → ρ.o i < gate u (f i)) := by
  intro hq
  induction i using (measure (rk true)).wf.induction with
  | h i ih =>
    have ha : Below u (m+1) (arg M ρ i) := Below.sum (argument (by trivial) hc hr hi
      (fun j hj _ hj' => (ih j hj' hj).1))
    have hb : Below u (m+1) (spArg (ρ.v i) z (arg M ρ i)) := Below.fold (by trivial) ha
    have he := column_eq h hs hJ hc hr hi
    suffices hh : ρ.o i < gate u (m+1) ∧ (High M i → ρ.o i < gate u (f i)) by
      refine ⟨?_,hh.2⟩
      rw [he];exact ⟨he ▸ hh.1,hb,trivial⟩
    rcases subscript h hs hJ hc hr hi with ⟨hg,hv⟩|⟨hg,hv⟩
    · suffices ho : ρ.o i < gate u (f i) from
        ⟨ho.trans_le (grow u (h.le i)),fun _ => ho⟩
      have hf := (h.active hs hJ hi hg).1
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
      have hq' : u = .tag → k ≠ 0 := by
        intro hu h0
        exact hq hu _ hi (by omega) hg
      have hl : arg M ρ i < gate u k := by
        apply sum_lt
        apply argument (positive (u := u) k) hc hr hi
        intro j hj hp hj'
        cases k with
        | zero =>
          obtain rfl : u = .row := by cases u with
            | row => rfl
            | tag => exact absurd rfl (hq' rfl)
          have hz := (h.rule hj hp hf).1 hk
          have hv' : ρ.v j = z := by rw [(hc j hj).2,vRhs,if_pos hz]
          rw [column_eq h hs hJ hc hr hj,hv']
          exact psi_lt_psi_z_iff.mpr (.inl (z_lt_psi _ _ _))
        | succ k =>
          rcases subscript h hs hJ hc hr hj with ⟨hg',_⟩|⟨_,hv'⟩
          · have := h.step hs hJ hj hp hg hg'
            exact ((ih j hj' hj).2 hg').trans_le (grow u (by omega))
          rw [column_eq h hs hJ hc hr hj,hv',gate_eq]
          exact psi_lt_psi_z_iff.mpr (.inl (Deep.nat_lt _))
      rw [he,hv,hk,gate_succ _ hq']
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,upper_fold (sum_form _) ha hl (positive _)⟩)
    refine ⟨?_,fun hh => absurd hh hg⟩
    rw [he,hv,gate_eq]
    exact psi_lt_psi_z_iff.mpr (.inl (Deep.nat_lt _))

theorem eval_bound (h : Track A.1 (m+1) f) (hq : u = .tag → Quiet A.1 f) :
    evaluate A.1 < point u (m+1) := by
  obtain ⟨hs,hJ⟩ := sInvXJ_std A.2.1 A.2.2
  obtain ⟨ρ,rk,hc,hr,he⟩ := evaluate_val A.2.1 A.2.2
  rw [← he,root]
  have hu : ∀ {l : List T}, (∀ x ∈ l, Form x ∧ x < point u (m+1)) → sumN l < point u (m+1) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact fun _ => z_lt_psi _ _ _
    | append_singleton l x ih =>
      intro hh
      obtain ⟨hf,hx⟩ := hh x (by simp)
      rw [sumN_snoc,((sum_form l).plus hf).fixed]
      apply lt_of_head_lt
      rcases head_add_or (sumN l) x with h'|h' <;> rw [h']
      · exact (head_le_self _).trans_lt (ih (fun t ht => hh _ (by simp [ht])))
      exact (head_le_self _).trans_lt hx
  apply hu
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  split
  · rename_i hz
    have hl := List.mem_range.mp hi
    have hv : ρ.v i = z := by rw [(hc i hl).2,vRhs,if_pos (e1_of_col hz)]
    have hb := (column h hs hJ hc hr hl hq).1
    refine ⟨form_o hc hl,?_⟩
    rw [column_eq h hs hJ hc hr hl,hv] at hb ⊢
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hb.2.1.lt⟩)
  exact ⟨.zero,z_lt_psi _ _ _⟩

theorem eval_lt (h : Fits A.1 (m+1)) : evaluate A.1 < point .row (m+1) := by
  obtain ⟨f,h⟩ := h
  exact eval_bound h (by simp)

theorem separates (m : Nat) : rank A < rank (layer (m+1)) ↔
    ∀ B, ReflTransGen trio.Rel B A → evaluate B.1 < point .row (m+1) := by
  refine ⟨fun h _ hr => eval_lt ((fits_iff.mpr h).down hr),fun h => ?_⟩
  by_contra! hn
  have hr : ReflTransGen trio.Rel (layer (m+1)) A := by
    rcases hn.eq_or_lt with he|he
    · rw [Common.injective he]
    exact (BMRank.rank_lt_iff.mp he).to_reflTransGen
  exact (h _ hr).ne (layer_value m)

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.separates
