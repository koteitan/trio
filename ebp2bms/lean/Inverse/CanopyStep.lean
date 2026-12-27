import Inverse.CanopyCopies
import Inverse.ArchCut

/-! # A root with arbitrarily many nonempty lifted matrices after upgraded pairs -/
namespace Ytosk.Inverse.Canopy
open T Levels Forest Graft
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (many omega_psi omega_ot)
open Mountain (Cargo upper repeated upper_limit upper_fs upper_succ)
open March (Read base)
open Ramp (ridge prior)
open Weak.Upper (threshold)

variable {S : Cargo} {M N P : Mat} {x y : T} {D : trio.State}

def trunk (S : Cargo) := base (entries 1 0 S)
def target (S : Cargo) := psi z (total S) z

theorem Good.read (h : Good S) (hn : S ≠ []) : Read 0 0 (entries 1 0 S) (total S) := by
  have ho := isOT_arg h.root
  have hh := with_row h.pos hn ho (March.empty 1) (U := []) (by simp [Groups.Sound]) rfl 0
  rw [show Mountain.row 1 0 [] = [] from rfl, List.append_nil, List.append_nil,
    show Mountain.weight [] = z from rfl, app_z_right, app_z_right] at hh
  exact ⟨_,hh,Mountain.total ho⟩

theorem Good.roots (h : Good S) (hn : S ≠ []) (hs : standard (trunk S)) :
    Roots (trunk S) (target S) :=
  (h.read hn).roots hs h.root

theorem Good.val (h : Good S) (hn : S ≠ []) (hs : standard (trunk S)) :
    evaluate (trunk S) = target S :=
  (h.roots hn hs).value hs.1 hs.2

theorem end_eq (S : Cargo) (M : Mat) (x : T) :
    trunk (S ++ [(M,x)]) = trunk S ++ piece 1 0 M := by
  rw [trunk, snoc]; rfl

theorem target_eq (S : Cargo) (M : Mat) (x : T) :
    target (S ++ [(M,x)]) = psi z (app (total S) (fruit x)) z := by
  rw [target,add]

theorem piece_step (P : Mat) (d r : Nat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (P ++ piece d r M) n = P ++ many (piece d r (expand M 1)) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  rw [many,piece,piece,← Mountain.repeat_tag (r := r) P (inside_floor (ht.child hm 1).1 d r)]
  conv_lhs => rw [he]
  simp [inside,lift_shift,TRIO.shiftr01,List.append_assoc]

theorem repeat_step (S : Cargo) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (trunk (S ++ [(M,x)])) n =
      trunk (S ++ repeated (expand M 1) (evaluate (expand M 1)) n) := by
  rw [end_eq,piece_step _ _ _ ht hm hz,trunk,trunk,entries_app,entries_repeat]; rfl

theorem repeat_fs (S : Cargo) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) :
    cof (target (S ++ [(M,x)])) = .omega ∧ ∀ n,
      fs (target (S ++ [(M,x)])) (natT n) =
        target (S ++ repeated (expand M 1) (evaluate (expand M 1)) n) := by
  rw [target_eq,fruit,Groups.successor ht hm hz,← app_assoc]
  have hc := (upper_succ (total S) (app Lift.W (evaluate (expand M 1)))).cof
  refine ⟨(omega_psi z hc 0).1,fun n => ?_⟩
  rw [(omega_psi z hc n).2,upper_fs,target,total_app,total_repeat]; rfl

/-- When the last payload disappears the final pair has a smaller value
    than an internal pair. This is the only change of shape. -/
def branch (S : Cargo) (n : Nat) := trunk S ++ March.chain 1 0 (n+1)
def branchVal (S : Cargo) (n : Nat) := psi z (app (total S) (March.carry n (prior 0))) z

theorem Good.branch_ot (h : Good S) (n : Nat) : isOT (branchVal S n) = true := by
  apply Arch.prefix_root h.root (March.prior_ot n 0)
  intro q hq
  apply le_trans _ (h.mem hq)
  cases n with
  | zero => exact (March.prior_lt 0).le.trans (show ridge ≤ threshold by decide)
  | succ n => exact (show ridge ≤ threshold by decide)

theorem Good.branch_roots (h : Good S) (n : Nat) (hs : standard (branch S n)) :
    Roots (branch S n) (branchVal S n) := by
  have ho := h.branch_ot n
  have hh := prepend h.pos (isOT_arg h.root) (March.run (March.empty 1) 0 n)
  rw [List.append_nil,app_z_right,← summands_app] at hh
  exact (show Read 0 0 (entries 1 0 S ++ March.chain 1 0 (n+1)) _ from
    ⟨_,hh,Mountain.total (isOT_arg ho)⟩).roots hs ho

theorem branch_between (S : Cargo) (n : Nat) :
    target (S ++ repeated [] z n) < branchVal S n ∧
      branchVal S n < target (S ++ repeated [] z (n+1)) := by
  rw [target,target,total_app,total_app,total_repeat,total_repeat,branchVal,
    show fruit z = ridge by rw [fruit,app_z_right];rfl, mulT_succ', March.carry,
    ← app_assoc,← app_assoc]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_z_right _).symm.trans_lt
    ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))⟩),wrap_lt _ (March.prior_lt _)⟩

/-- Following a cofinal family of approximants needs just these two cases. -/
inductive Shape : Mat → T → Prop
  | full {S : Cargo} (h : Good S) (hn : S ≠ []) : Shape (trunk S) (target S)
  | tail {S : Cargo} (h : Good S) (n : Nat) : Shape (branch S n) (branchVal S n)

theorem Shape.roots (h : Shape M x) (hs : standard M) : Roots M x := by
  cases h with
  | full h hn => exact h.roots hn hs
  | tail h n => exact h.branch_roots n hs

/-- Copying a successor payload either commutes exactly or lands strictly
    between consecutive fundamental sequence terms. -/
theorem successor_window (h : Good (S ++ [(M,x)])) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    ∃ t, Shape (expand (trunk (S ++ [(M,x)])) (n+1)) t ∧
      fs (target (S ++ [(M,x)])) (natT n) < t ∧
      t ≤ fs (target (S ++ [(M,x)])) (natT (n+1)) := by
  obtain ⟨hc,hf⟩ := repeat_fs S ht hm hz
  have hi := Nested.increasing hc (Nat.lt_succ_self n)
  have ho := (omega_ot h.root hc (n+1)).1
  change isOT (fs (target (S ++ [(M,x)])) (natT (n+1))) = true at ho
  dsimp only at hi
  rw [hf] at ho
  rw [repeat_step S ht hm hz,hf,hf]
  by_cases he : expand M 1 = []
  · rw [he,show evaluate [] = z from rfl]
    have hb : trunk (S ++ repeated [] z (n+1)) = branch S n := by
      rw [trunk,entries_app,entries_repeat]
      change trunk S ++ many (Port.core 1 0) (n+1) = _
      have heq (k : Nat) : many (Port.core 1 0) k = March.chain 1 0 k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [March.chain_end,← ih];simp [many,List.range_succ]
      rw [heq];rfl
    rw [hb]
    exact ⟨_,.tail h.left n,(branch_between S n).1,(branch_between S n).2.le⟩
  have hg : Good (S ++ repeated (expand M 1) (evaluate (expand M 1)) (n+1)) :=
    ⟨h.pos.left.join (Positive.repeat (ht.child hm 1).1 he _),ho⟩
  rw [hf,hf] at hi
  exact ⟨_,.full hg (by simp [repeated]),hi,le_rfl⟩

theorem limit_fs (S : Cargo) (M : Mat) (hc : cof x = .omega) :
    cof (target (S ++ [(M,x)])) = .omega ∧ ∀ n,
      fs (target (S ++ [(M,x)])) (natT n) =
        target (S ++ [(M,fs x (natT n))]) := by
  have hn : x ≠ z := by rintro rfl; contradiction
  have ha : cof (app Lift.W x) = .omega := by rw [cof_app _ hn,hc]
  have hh := upper_limit (total S) ha
  rw [target_eq,fruit]
  refine ⟨(omega_psi z hh.1 0).1,fun n => ?_⟩
  rw [(omega_psi z hh.1 n).2,hh.2,fs_app _ hn,target_eq];rfl

theorem first_step (ih : Earlier D) : Scheme.Induct Shape D := by
  intro E hl t hr _
  have ht := ih E (BMRank.rank_lt_iff.mp hl)
  unfold Certified at ht
  rw [(hr.roots E.2).value E.2.1 E.2.2] at ht
  exact ht

theorem solve (h : Good (S ++ [(M,x)])) (he : D.1 = trunk (S ++ [(M,x)]))
    (ih : Scheme.Induct Shape D) : Tree D.1 (target (S ++ [(M,x)])) := by
  have hr : Roots D.1 (target (S ++ [(M,x)])) := by
    rw [he];exact h.roots (by simp) (he ▸ D.2)
  obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := h.pos _ (List.mem_append_right _ List.mem_cons_self)
  by_cases hz : col M (M.length-1) = (0,0,0)
  · have hc := (repeat_fs S ht hm hz).1
    refine (Scheme.solved_seq (P := []) (by rw [he];simp [trunk,March.base]) hr hc ?_ ih).1
    intro n
    have hs : standard (expand (trunk (S ++ [(M,x)])) (n+2)) := by
      rw [← he];exact (trio.step D _).2
    obtain ⟨t,hv,hl,hu⟩ := successor_window h ht hm hz (n+1)
    rw [he]
    exact ⟨t,hv,(hv.roots hs).ot,((Nested.increasing hc (Nat.lt_succ_self n)).trans hl).le,
      hu.trans_lt (omega_ot hr.ot hc _).2⟩
  have hc := (Tower.limit_cof ht hm hz).2
  obtain ⟨hl,hf⟩ := limit_fs S M hc
  have hu : D.1 = (trunk S ++ Port.core 1 0) ++ liftBy 2 M := by
    rw [he,end_eq,piece_eq,List.append_assoc]
  refine (Scheme.moving_solved (P := []) ⟨by decide,hl,?_⟩ ht hm hz hu hr ih).1
  intro n N hv
  have hn : N ≠ [] := by
    rintro rfl
    exact Normal.omega_pos hc n hv.eval.symm
  have ho := (omega_ot hr.ot hl (n+1)).1
  have eqt : fs (target (S ++ [(M,x)])) (natT (n+1)) = target (S ++ [(N,fs x (natT (n+1)))]) := by
    rw [hf,target_eq,target_eq]
  rw [eqt] at ho ⊢
  have hg : Good (S ++ [(N,fs x (natT (n+1)))]) := ⟨h.left.pos.snoc hv hn,ho⟩
  have eq : trunk S ++ Port.core 1 0 ++ liftBy 2 N = trunk (S ++ [(N,fs x (natT (n+1)))]) := by
    rw [end_eq,piece_eq,List.append_assoc]
  rw [eq]
  exact .full hg (by simp)

theorem tree_at (h : Good (S ++ [(M,x)])) (he : D.1 = trunk (S ++ [(M,x)]))
    (ih : Earlier D) : Tree D.1 (target (S ++ [(M,x)])) :=
  solve h he (first_step ih)

#print axioms successor_window
#print axioms tree_at
end Ytosk.Inverse.Canopy
