import Inverse.ArchLimit
import Inverse.FanTop

/-! # The root with two independent repetition counts -/
namespace Ytosk.Inverse.Arch
open T Levels Forest Relation Graft
open Groups (liftBy Sound)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq Induct)
open Normal (omega_psi omega_ot)
open Mountain (Cargo box upper weight row shelf fs_W upper_limit upper_succ upper_fs
  repeated_weight repeated_row box_step bare)
open Dock (Result extend_range)
open BMRank (rank)
open Fan (read_base)
open Weak.Upper (threshold)
open Ramp (prior ridge)
open March (Read base)
variable {k n h : Nat} {m : Count} {D E : trio.State} {L S U V : Cargo} {P M Q : Mat} {x b y t : T}


def summit : trio.State :=
  ⟨[(0,0,0),(1,1,1),(2,1,0),(2,0,0),(2,0,0)],Locate.accepts_iff.mp (by decide)⟩
def ceiling := psi z (upper (app (app Lift.W one) one)) z
def line (m : Count) := base (chain 1 0 m)
def tail (m : Count) := line m ++ [(1,1,1)]
def value (m : Count) := psi z (peak m 0) z
def mark (m : Count) := psi z (amount (inc m)) z

theorem triple_line (h : Nat) : line (start h) = [(0,0,0)] ++ triples h 0 1 := by
  simp [line,March.base,triples,train,row]

theorem child (h : Nat) : expand summit.1 h = line (start h) := by
  rw [triple_line,triples_eq]
  exact Mountain.repeat_tag (d:=1) (r:=0) [(0,0,0)] (L:=[(2,1,0),(2,0,0)]) (by
    intro i hi
    change i < 2 at hi
    interval_cases i <;> exact le_rfl) h

theorem descend (h n : Nat) : expand (line (start (h+1))) n = line ⟨h,n⟩ := by
  rw [triple_line,triples_next,← List.append_assoc,Grove.Peak.expand_top,triples_eq]
  simp [line,March.base,chain]

theorem std (m : Count) : standard (line m) := by
  obtain ⟨h,n⟩ := m
  rw [← descend,← child]
  have hh := Std.exp (h+1) summit.2.1
  exact ⟨.exp _ hh,expand_ne_SRO hh _⟩

theorem after (m : Count) : line (inc m) = tail m ++ [(2,1,0)] := by
  rw [line,chain_end,tail,line,List.append_assoc];rfl

theorem before (m : Count) : standard (tail m) := by
  have hh := std (inc m)
  rw [after] at hh
  simpa using Sibling.take (i := (tail m).length) hh

theorem line_read (m : Count) : Read 0 0 (chain 1 0 (inc m)) (peak m 0) := by
  simpa using read_peak (m := m) (r := 0) (March.empty 1) (by simpa using peak_ot m 0)

theorem line_roots (m : Count) : Roots (line (inc m)) (value m) :=
  (line_read m).roots (std _) (prior_ot m 0)

theorem expand_tail (m : Count) (n : Nat) :
    expand (tail m) (n+1) = line m ++ rises 1 1 m [] n := by
  have he := expand_bare [] 0 0 m (n+1) (L := []) (by simp [Groups.Sound])
  rw [rises_next] at he
  simpa [tail,line,March.base,unit,row] using he

theorem mark_limit (m : Count) : cof (mark m) = .omega := by
  rw [mark,amount_inc]
  exact (omega_psi _ (by rw [cof_app _ (show ridge ≠ z by decide)];rfl) 0).1

theorem seq (m : Count) (n : Nat) : fs (mark m) (natT (n+1)) = psi z (peak m n) z := by
  rw [mark,amount_inc,
    (omega_psi z (show cof (app (amount m) ridge) = .omega by
      rw [cof_app _ (show ridge ≠ z by decide)];rfl) _).2,fs_app _ (show ridge ≠ z by decide)]
  change psi z (app (amount m) (fs (upper Lift.W) (natT (n+1)))) z = _
  rw [upper,(omega_psi _ (show cof Lift.W = .omega from rfl) _).2,Mountain.fs_W];rfl


theorem exhaust (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true)
    (ha : Atomic E.1) (hp : TRIO.seqlex P E.1) (he : rank E ≤ rank D) :
    Rep P b E.1 (evaluate E.1) ∧ isOT (evaluate E.1) = true := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing t with
  | h D rec =>
    obtain ⟨ht,hc⟩ := resolve s h ho
    rcases he.eq_or_lt with h'|h'
    · rw [Common.injective h',ht.eval];exact ⟨h,ho⟩
    obtain ⟨B,hb,hh,v,hv,hv'⟩ := hc E ha hp h'
    exact rec B (BMRank.rank_lt_iff.mp hh) hv hv' hb

theorem range (s : After.Base P b)
    (h : Rep P b D.1 t) (ho : isOT t = true) : Low.Range P D.1 := by
  intro E hc hp he
  obtain ⟨hr,hv⟩ := exhaust s h ho hc.1 hp (Criterion.lex_le he)
  exact ⟨(resolve s hr hv).1,(hr.data s E.2 hv).2.1⟩

#print axioms resolve
#print axioms range
end Ytosk.Inverse.Arch

