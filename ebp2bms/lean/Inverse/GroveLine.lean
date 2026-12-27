import Inverse.GroveBounded

/-! # The nested sequence after a general prefix -/
namespace Ytosk.Inverse.Grove.Peak
open T Forest Levels
open Normal (feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Weak (Base)
open Weak.Upper (threshold)
open Low (part Large)
variable {P M N R : Mat} {b x t : T} {i j n : Nat} {A B : trio.State}

abbrev bound := Weak.Higher.ceiling
def line (b : T) (n : Nat) := psi z (app b (tail n)) z

theorem line_ot (s : Base P b) (h : Large P bound) (hl : bound ≤ b) :
    isOT (Low.val b bound) = true := by
  have hh := s.tree.data.2.2.ot
  have ha := isOT_app_of (isOT_arg hh) (by decide : isOT (part bound) = true) (s.ge h)
  have he : bound < app b (part bound) := hl.trans_lt (lt_app_of (by decide))
  refine isOT_psi_iff.mpr ⟨rfl,ha,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh _ hq).trans_le (le_app_self _ _)
  exact ((show ∀ r ∈ comps z (part bound), r ≤ bound by decide) q hq).trans_lt he

theorem part_fs (n : Nat) : fs (part bound) (natT n) = tail (n+1) := by
  have hn : bound ≠ z := by decide
  have hh : cof bound = .big one := by decide
  have he (x : T) : fs bound x = app threshold x := by
    unfold bound Weak.Higher.ceiling
    rw [fs_app _ (by decide : Om two ≠ z)];rfl
  have hg : gam one bound n = tail n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih];rfl
  rw [part,fs_psi_diag hn hh (by decide),hg,he];rfl

theorem seq_cof (b : T) : cof (app b (part bound)) = .omega := by
  rw [cof_app _ (by decide : part bound ≠ z)];rfl

theorem seq_fs (b : T) (n : Nat) : fs (Low.val b bound) (natT n) = line b (n+1) := by
  rw [Low.val,(omega_psi _ (seq_cof _) _).2,fs_app _ (by decide : part bound ≠ z),part_fs];rfl

theorem line_lt (s : Base P b) (h : Large P bound) (hl : bound ≤ b) (n : Nat) :
    isOT (line b n) = true ∧ line b n < Low.val b bound := by
  cases n with
  | zero =>
    rw [line,tail,app_z_right]
    exact ⟨s.tree.data.2.2.ot,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by decide)⟩)⟩
  | succ n =>
    rw [← seq_fs];exact omega_ot (line_ot s h hl) (omega_psi _ (seq_cof b) 0).1 _

theorem represent (s : Base P b) (h : Large P bound) (hl : bound ≤ b) (n : Nat) :
    Rep P b (P ++ blocks 1 n) (line b n) := by
  have hr : Run b z 1 [] b b := .root s.tree.data.2.2.ot
  cases n with
  | zero => exact ⟨_,_,hr.body,rfl,by rw [line,tail,app_z_right]⟩
  | succ n =>
    have hu := inner b 1 n
    have hx := (omega_ot (by decide : isOT ceiling = true) cofinality n).2
    rw [fs_eq] at hx
    have hy := (((psi_lt_psi_z_iff.mp hx).resolve_left (lt_irrefl _)).2).trans_le hl
    have ho := (line_lt s h hl (n+1)).1
    have hw := isOT_arg ho
    have hh := tail_ot (n+1)
    have he : feed z b 0 (app threshold (tail n)) = app b (tail (n+1)) :=
      step_append hh hw fun he => (hy.not_ge (le_of_lt he)).elim
    have hf : Ramp.Edge z b b 0 (app threshold (tail n)) :=
      .inl ⟨fun h _ => (((z_le _).trans_lt hy).ne' h).elim,
        .inl ⟨hh,by rw [he];exact ho,hw,hw,fun _ ht => (hy.not_ge (le_of_lt ht)).elim,
        fun _ _ _ he => (show z ≠ idx 0 by decide) he |>.elim⟩⟩
    have hg := hr.attach hu hf
    rw [he] at hg
    exact ⟨_,_,hg.body,by rw [blocks_next,rowAt,List.cons_append];rfl,rfl⟩

theorem sequence_tree (s : Base P b) (h : Large P bound) (hl : bound ≤ b) (n : Nat)
    (hs : standard (P ++ blocks 1 n)) : Tree (P ++ blocks 1 n) (line b n) :=
  Bounded.resolve (D:=⟨_,hs⟩) (u:=part bound) s
    ((show z < bound by decide).trans_le hl).ne' h (represent s h hl n)
    (line_lt s h hl n).1 (line_lt s h hl n).2.le

#print axioms sequence_tree
end Ytosk.Inverse.Grove.Peak

