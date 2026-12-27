import Inverse.WeakQuadRead

/-! # The four-column block at the first Fan threshold -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


open March (chain peak carry)
open Ramp (ridge)
open Mountain (upper)
open Normal (feed omega_ot)
open Levels (idx)

theorem block_ok : Block block := by
  refine ⟨by decide,rfl,fun j hj hl => ?_⟩
  change j < 4 at hl
  interval_cases j <;> decide

theorem expand_limit (P : Mat) (n : Nat) :
    expand (limit P) n = diag P ++ March.chain 2 1 n := by
  let N := limit P
  obtain ⟨_,h2,h3,h4⟩ := cols P
  have hl : N.length = P.length+4 := len P
  have hu : N.length-1 = P.length+3 := by omega
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col h4,e2_of_col h4]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some (P.length+1) := by
    rw [ht,hu];exact last P
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col h4]; simp
  have hg (j : Nat) : TRIO.gcopy N (P.length+1) 2 0 0 j = Port.core 2 1 := by
    unfold N
    simp [TRIO.gcopy,List.range'_succ,← entry_eq,e0_of_col h2,e0_of_col h3,
      e1_of_col h2,e1_of_col h3,e2_of_col h2,e2_of_col h3,Port.core]
  have he : (List.range n).flatMap (fun _ => Port.core 2 1) = March.chain 2 1 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,March.chain_end];simp
  have ht' : N.take (P.length+1) = diag P := by rw [show N = diag P ++ [(2,2,1),(3,2,0),(3,0,0)] by simp [N,limit,diag,block],show P.length+1 = (diag P).length by simp [diag],List.take_left]
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',show N.length-1-(P.length+1) = 2 by omega,TRIO.gcopies]
  simp only [hg,he]

theorem ot (s : Base P b) (hp : Low.Large P threshold) (hl : threshold ≤ b)
    (hx : x ≤ threshold) (ho : isOT (psi z x z) = true) : isOT (Low.val b x) = true := by
  have hh := s.tree.data.2.2.ot
  have ht := isOT_app_of (isOT_arg hh) (Fan.to_node ho 0) (fun q hq =>
    (show part x ≤ part threshold from hx.elim (fun h => (Low.part_lt h).le)
      (fun h => h ▸ le_rfl)).trans (s.ge hp q hq))
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh q hq).trans_le (le_app_self _ _)
  apply lt_of_le_of_lt _ ((hx.trans hl).trans_lt (lt_app_of (show part x ≠ z by simp [part])))
  change q ∈ (x :: (comps z x ++ [z])) ++ [] at hq
  simp at hq
  rcases hq with rfl|hq|rfl
  · exact le_rfl
  · exact (comps_lt ho _ hq).le
  exact z_le _

theorem rep (s : Base P b) (hp : Low.Large P threshold) (hl : threshold ≤ b) (n : Nat) :
    Fan.Rep P b (expand (limit P) (n+1)) (Low.val b (peak n 1)) := by
  have hu : Fan.Run b (idx 0) 2 (March.chain 2 1 (n+1)) (peak n 1) (peak n 1) := .peak
  have hy := (Train.peak_lt n 1).trans_le hl
  have ho := ot s hp hl (Train.peak_lt n 1).le (March.prior_ot n 1)
  have hw := isOT_arg ho
  have hh := March.peak_node n 0 1
  have he : feed z b 0 (peak n 1) = app b (node 0 (peak n 1)) :=
    step_append hh hw fun he => (hy.not_ge (le_of_lt he)).elim
  have hf : Ramp.Edge z b b 0 (peak n 1) :=
    .inl ⟨fun h _ => (((z_le _).trans_lt hy).ne' h).elim,
      .inl ⟨hh,by rw [he];exact ho,hw,hw,fun _ ht => (hy.not_ge (le_of_lt ht)).elim,
      fun _ _ _ he => (show z ≠ idx 0 by decide) he |>.elim⟩⟩
  have hg := (Fan.Run.root s.tree.data.2.2.ot).attach hu hf
  rw [he] at hg
  exact ⟨_,_,hg.body,by simp [expand_limit,diag],rfl⟩


theorem tree (hg : Fixed.Large P) (s : Base P b) (hl : threshold ≤ b) (hp : Low.Large P threshold)
    (hs : standard (limit P)) : Tree (limit P) (Low.val b threshold) := by
  let f : Nat → T := fun n => match n with
    | 0 => Low.val b z
    | j+1 => Low.val b (peak j 1)
  have ha : Atomic (limit P) := (Blocks.large hg block_ok).atomic
  have ho := ot s hp hl le_rfl (by decide)
  have hr := s.extend ha hs.1 hs.2 (raw s hp hs) ho
  refine .node f hs.1 hs.2 hr ?_ ?_ ?_
  · rintro (_|n) _
    · have he : expand (limit P) 0 = diag P := by simp [expand_limit,March.chain]
      have ht : standard (diag P) := he ▸ (trio.step ⟨_,hs⟩ 0).2
      rw [he];exact advance s ht.1 ht.2
    exact (Train.resolve (D := trio.step ⟨_,hs⟩ (n+1)) s hp (rep s hp hl n)
      (ot s hp hl (Train.peak_lt n 1).le (March.prior_ot n 1))).1
  · rintro (_|n) _
    · exact Low.val_lt b (by decide : z < threshold)
    exact Low.val_lt b (Train.peak_lt n 1)
  intro y hy hlt
  have hf := Low.limit_fs b (by decide : threshold ≠ z) (by decide)
  obtain ⟨n,he⟩ := fs_cof_omega _ ho (hf 0).1 _ hy hlt
  rw [(hf n).2,threshold,upper,fs_succ_arg] at he
  exact ⟨n+1,(he.trans (Low.val_lt b (show mulT ridge n < peak n 1 from
    lt_app_of (by decide : Ramp.prior 1 ≠ z)))).le⟩

#print axioms tree
end Quad
end Ytosk.Inverse.Weak
