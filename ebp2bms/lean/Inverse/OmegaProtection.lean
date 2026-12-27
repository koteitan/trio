import Inverse.OmegaSeparation
import Ytosk.V3InvTake2

/-! # Protection of the terminal level against upgrades in later expansions -/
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

def Short (M : Mat) (m : Nat) := ∃ f, Track M m f ∧ Quiet M f

theorem Quiet.take (h : Quiet M f) (n : Nat) : Quiet (M.take n) f := by
  intro i hi hf hu
  rw [List.length_take] at hi
  apply h i (by omega) hf
  rcases hu with h'|⟨k,hk⟩
  · left;rwa [entry_take _ _ (by omega)] at h'
  exact .inr ⟨k,(upg_of_take hk).2⟩

section
variable (hl : r + L + 1 = M.length) (hL : 0 < L) (hn : 1 ≤ n)
local notation "N" => TRIO.gexp M r L d e n

include hl hL hn in
theorem flat (h : Quiet M f) (hs : SInv M) (hp : par M 0 (r+L) = some r)
    (he : entry M 2 (r+L) = 0) :
    Quiet (TRIO.gexp M r L 0 0 n) (f ∘ phi0 r L) := by
  intro i hi hf hh
  apply h (phi0 r L i) (by
    unfold phi0
    have := Nat.mod_lt (i-r) hL
    split <;> omega) hf
  rcases hh with h2|⟨k,hk⟩
  · left;rwa [Shield.row_two hl hL hi] at h2
  right
  rcases lt_or_ge i r with ht|ht
  · rw [phi0_lt ht]
    rw [upg_pre0 hl hL hp hn (by omega)] at hk
    exact ⟨_,hk⟩
  rw [TRIO.gexp_length hl] at hi
  obtain ⟨j,q,hj,hq,rfl⟩ := TRIO.gexp_pos_decomp hL ht hi
  rw [phi0_copy hq]
  by_cases ht : q+1 < L
  · rw [upg_copy0 hl hL hp hn hj ht] at hk
    obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨_,hu⟩
  rw [show q = L-1 by omega] at hk ⊢
  by_cases hj' : j+1 < n
  · rw [upg_copy_last0 hl hL hp hn hs.r0p hs.z2 he hj'] at hk
    obtain ⟨u,hu,_⟩ := Option.map_eq_some_iff.mp hk
    exact ⟨_,hu⟩
  have := upg_succ_lt hk
  rw [TRIO.gexp_length hl] at this
  rw [show n = j+1 by omega,Nat.succ_mul] at this
  omega

/- For an upgrade of a marked position in a shifted block there was
already an upgrade strictly before the deleted column. -/
include hl hL hn in
theorem pull (hp : par M 1 (r+L) = some r) (hd : entry M 0 (r+L) = entry M 0 r + d)
    (hr : entry M 2 r = 0) (he : e = 0 ∨ e = 1)
    (hi : i < (N).length) (hneq : phi0 r L i ≠ r) (hk : upg N i = some k) :
    ∃ j, j < r+L ∧ upg M (phi0 r L i) = some j := by
  have ha := anc0_of_par M 1 _ _ hp
  have hpath := hpath_of_par1 hp ha (by omega)
  have hpos : 0 < d := by have := anc0_e0_lt ha (by omega);omega
  have hg := le1_par1_up (TRIO.le1_refl (by omega)) hp (by omega)
  obtain ⟨q,hq⟩ := par0_of_anc ha (by omega)
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    rw [TRIO.gexp_length hl,Nat.succ_mul] at hi
    by_cases hi' : i < r+L
    · rw [phi0_lt_x hi']
      by_cases hn' : n = 0
      · subst n
        have hs := upg_succ_lt hk
        rw [TRIO.gexp_length hl,Nat.zero_add,one_mul] at hs
        have ht := upg_lt (by rw [TRIO.gexp_length hl,Nat.zero_add,one_mul];exact hi') hk
        rw [TRIO.gexp_length hl,Nat.zero_add,one_mul] at ht
        rw [← upg_take _ hs,gexp_take_x hl hn,upg_take M hs] at hk
        exact ⟨_,ht,hk⟩
      exact ⟨k,upg_N2g hl hL ha hq hd (by omega) hr hi' hk⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
    have hphi : phi0 r L (r+L+u) = phi0 r L (r+u) := by
      simp [phi0, Nat.add_assoc,Nat.add_mod_left]
    rw [hphi] at hneq ⊢
    have hu : 0 < u := by
      by_contra! hh
      simp [show u = 0 by omega,phi0] at hneq
    have hn' : 2 ≤ n+1 := by by_contra! hh;rw [show n = 0 by omega,zero_mul] at hi;omega
    have hlt : u < (n+1-1)*L := by simp;omega
    have hi' : r+u < (TRIO.gexp M r L d e n).length := by rw [TRIO.gexp_length hl];omega
    rcases he with he|he
    · subst e
      rw [upg_copy hl hL ha hd hn' hpath hu hlt] at hk
      obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp hk
      exact ih (by omega) hi' hneq ht
    · subst e
      rw [upg_copy2 hl hL ha hd hn' hpos (by decide) hg hr hu hlt] at hk
      obtain ⟨t,ht,_⟩ := Option.map_eq_some_iff.mp hk
      exact ih (by omega) hi' hneq ht

include hl hL hn in
theorem shifted (hp : par M 1 (r+L) = some r) (hd : entry M 0 (r+L) = entry M 0 r + d)
    (hr : entry M 2 r = 0) (he : e = 0 ∨ e = 1) (hf : f r = 0)
    (h : ∀ i, i < r+L → f i = 1 → entry M 2 i ≠ 1 ∧
        ∀ j, j < r+L → upg M i ≠ some j) : Quiet N (f ∘ phi0 r L) := by
  intro i hi h1 hh
  have hh' : phi0 r L i < r+L := by
    unfold phi0
    have := Nat.mod_lt (i-r) hL
    split <;> omega
  obtain ⟨ht,hu⟩ := h _ hh' h1
  rcases hh with h2|⟨k,hk⟩
  · rw [Shield.row_two hl hL hi] at h2;contradiction
  have hne : phi0 r L i ≠ r := by intro h';simp [Function.comp,h',hf] at h1
  obtain ⟨j,hj,hj'⟩ := pull hl hL hn hp hd hr he hi hne hk
  exact hu _ hj hj'

end

/-- An upgrade to the very last column is harmless, since no copy keeps
that target. A row-2 zero in the last position rules it out entirely. -/
def Loose (M : Mat) (f : Nat → Nat) :=
  ∀ i, i < M.length → f i = 1 → entry M 2 i ≠ 1 ∧
    ∀ j, j+1 < M.length → upg M i ≠ some j

theorem Quiet.loose (h : Quiet M f) : Loose M f :=
  fun _ hi hf => ⟨fun h' => h _ hi hf (.inl h'),fun j _ h' => h _ hi hf (.inr ⟨j,h'⟩)⟩

theorem Loose.take (h : Loose M f) (hn : n < M.length) : Quiet (M.take n) f := by
  intro i hi hf hh
  have ht := hi
  rw [List.length_take] at hi
  obtain ⟨he,hu⟩ := h i (by omega) hf
  rcases hh with h2|⟨j,hj⟩
  · rw [entry_take _ _ (by omega)] at h2;contradiction
  have := upg_lt ht hj
  rw [List.length_take] at this
  exact hu _ (by omega) (upg_of_take hj).2

theorem Loose.expand (hq' : Loose M f) (h : Track M m f) (hs : SInvX M) (hJ : RowJ M)
    (n : Nat) : Short (Ytosk.expand M n) m := by
  by_cases he : M.length < 2
  · rw [expand_short he]
    exact ⟨f,by simpa using h.take 0,by intro i hi;simp at hi⟩
  rcases expand_cases M n (by omega) with he|⟨r,hp,he⟩
  · rw [he];exact ⟨f,h.take _,hq'.take (by omega)⟩
  rw [he]
  have hl := par_lt _ _ _ _ hp
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [gexp_n0];exact ⟨f,h.take _,hq'.take (by omega)⟩
  have hq : r + (M.length-1-r) = M.length-1 := by omega
  have ha := anc0_of_par _ _ _ _ hp
  refine ⟨_,h.expandAt hs hJ hp hn,?_⟩
  by_cases hz : TRIO.srow M (M.length-1) = 0
  · have hx : entry M 2 (M.length-1) = 0 := by
      unfold TRIO.srow at hz
      rw [entry_eq];split_ifs at hz;omega
    have ht : Quiet M f := by
      intro i hi hf hh
      obtain ⟨he,hu⟩ := hq' i hi hf
      rcases hh with h2|⟨k,hk⟩
      · exact he h2
      have := upg_lt hi hk
      have := upg_target_e2 hk
      by_cases hh : k = M.length-1
      · subst k;omega
      exact hu _ (by omega) hk
    rw [hz] at hp ⊢
    simp only [lt_self_iff_false,↓reduceIte,show ¬ 1 < (0:Nat) by decide]
    exact flat (by omega) (by omega) hn ht hs.toSInv (by rw [hq];exact hp) (by rw [hq];exact hx)
  have ht : TRIO.srow M (M.length-1) ≤ 2 := by unfold TRIO.srow;split_ifs <;> omega
  have h1 : par M 1 (M.length-1) = some r := by
    rcases show TRIO.srow M (M.length-1) = 1 ∨ TRIO.srow M (M.length-1) = 2 by omega with h'|h' <;>
      rw [h'] at hp
    · exact hp
    exact par1_of_par2 hs.z2 hs.toSInv.z1c (by omega) hp
  have he0 : entry M 0 r < entry M 0 (M.length-1) := anc0_e0_lt ha hl.ne
  refine shifted (by omega) (by omega) hn (by rw [hq];exact h1) ?_
    (e2_r_zero h1 ha hl.ne hs.z2 hs.toSInv.z1c) ?_ (h.cold (by omega) h1) ?_
  · rw [hq,if_pos (by omega)]
    exact (Nat.add_sub_of_le he0.le).symm
  · rw [← entry_eq,← entry_eq,T0H10Core.par1_row_eq_succ hs.r1s h1]
    split <;> omega
  intro i hi hf
  obtain ⟨he,hu⟩ := hq' i (by omega) hf
  exact ⟨he,fun j hj => hu j (by omega)⟩

theorem Short.down (h : Short A.1 m) (hr : ReflTransGen trio.Rel B A) : Short B.1 m := by
  induction hr with
  | refl => exact h
  | @tail D E _ hr ih =>
    obtain ⟨_,n,rfl⟩ := hr
    obtain ⟨hs,hj⟩ := sInvXJ_std E.2.1 E.2.2
    obtain ⟨f,h,hq⟩ := h
    exact ih (hq.loose.expand h hs hj n)

end Ytosk.Inverse.Index.Strip
#print axioms Ytosk.Inverse.Index.Strip.Short.down
