import Inverse.VaultDiagonal

/-! # Closing the limit of arbitrary finite repetitions of a pair -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

def runs (n d : Nat) := many (pair (d+1)) n

theorem pairs (n : Nat) : Row (runs n) (mulT Row.tip n) := by
  have hh := zero.iterateRows (x:=tip) (M:=fun d => pair (d+1)) (fun g => g.diag) n
  exact hh

def lastM (d : Nat) : Mat := pair (d+1) ++ [(d+2,0,0)]
def lastT := node 1 (app (Om one) one)

theorem last_fs (n : Nat) : cof lastT = .omega ∧ fs lastT (natT n) = mulT Row.tip n :=
  ⟨cof_succ_arg _ _,fs_succ_arg _ _ _⟩

theorem last_expand (A : Mat) (d n : Nat) :
    expand (A ++ lastM d) n = A ++ runs n d := by
  rw [lastM,← List.append_assoc]
  apply Badge.repeat_at (r:=1) (d:=d+1) (L:=[(d+2,1,0)])
  intro i hi
  change i < 1 at hi
  rw [show i = 0 by omega];exact le_rfl

theorem last_pre (d : Nat) : Prefix (d+1) (lastM d) lastT := by
  have ht : Tree [(0,0,0)] one := Canopy.single
  have he : lastM d = (d+1,2,0)::((d+2,1,0)::liftBy (d+2) [(0,0,0)]) := by
    simp [lastM,pair,Groups.lift_shift,TRIO.shiftr01]
  rw [he]
  have hh : Word (d+2) ((d+2,1,0)::liftBy (d+2) [(0,0,0)]) (app (Om one) one) :=
    .cons (r:=0) (Word.nil _) (.ground ht)
  refine ⟨fun hi => Spire.node_floor (Badge.layout hh).lower 1 hi,?_⟩
  intro L x hl ho
  exact Deep.plain_cons (Spire.read_word hh (by decide)) hl (r:=1) (c:=app (Om one) one)
    (by decide) ho

theorem last_row : Row lastM lastT := by
  apply build last_pre
  · intro d
    simp [lastM,pair,Groups.lift_shift,TRIO.shiftr01]
  · intro q hq
    rw [amount,summands_app] at hq
    rcases List.mem_append.mp hq with hq|hq <;> rw [List.mem_singleton.mp hq] <;> decide
  intro d P A F E ctx hd hr
  have hv := ctx.lim (by decide : lastT ≠ z) (last_fs 0).1
  refine Scheme.solved_seq (D:=E) (by rw [hd];simp [panel,lastM]) hr (hv 0).1 ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hv 0).1 (n+2)
  refine ⟨_,?_,hot,(Nested.increasing (hv 0).1 (by omega : n < n+2)).le,hlt⟩
  rw [(hv _).2,(last_fs _).2] at hot ⊢
  rw [hd,panel,← List.append_assoc,last_expand,List.append_assoc]
  have hl := (omega_ot (by decide : isOT lastT = true) (last_fs 0).1 (n+2)).2
  rw [(last_fs _).2] at hl
  exact ctx.use (pairs _) hl.le hot
end Row

namespace Upper
open Row
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def top : trio.State := ⟨Crown.Q ++ lastM 1,Locate.accepts_iff.mp (by decide)⟩
def value := initial.val Inlay.arg lastT

theorem close_row {R v} (h : Row R v) (hs : standard (Crown.Q ++ R 1))
    (ho : isOT (initial.val Inlay.arg v) = true) :
    After.Closed Canopy.roof.1 (Crown.Q ++ R 1) (initial.arg Inlay.arg v) := by
  rw [Crown.Q,List.append_assoc] at hs ⊢
  exact h.outer Canopy.large.toBase le_rfl hs ho

theorem closed_top : After.Closed Canopy.roof.1 top.1 (initial.arg Inlay.arg lastT) :=
  close_row last_row top.2 (by decide)

theorem top_tree : Tree top.1 value := closed_top.seed.tree
theorem top_range : Low.Range Witness.highM.1 top.1 :=
  Canopy.full_range.trans closed_top.range

theorem step_matrix (n : Nat) : expand top.1 n = Crown.Q ++ many [(2,2,0),(3,1,0)] n :=
  last_expand _ 1 n

theorem seq (n : Nat) :
    cof value = .omega ∧ fs value (natT n) = initial.val Inlay.arg (mulT Row.tip n) := by
  have hv := initial.val_lim Inlay.arg (by decide : lastT ≠ z) (last_fs n).1 n
  rw [(last_fs _).2] at hv
  exact hv

theorem step_eval (n : Nat) : evaluate (expand top.1 n) = fs value (natT n) := by
  have hs : standard (expand top.1 n) := (trio.step top _).2
  have ho := (omega_ot top_tree.data.2.2.ot (seq n).1 n).1
  rw [(seq _).2] at ho ⊢
  rw [step_matrix] at hs ⊢
  exact (close_row (pairs n) hs ho).seed.tree.eval

#print axioms top_tree
#print axioms top_range
#print axioms step_eval
end Upper
end Ytosk.Inverse.Vault
