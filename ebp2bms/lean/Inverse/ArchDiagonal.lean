import Inverse.ArchDeck

/-! # Diagonal copies with and without absorption of the last marker -/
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

def lineState (m : Count) : trio.State := ⟨line m,std _⟩
def tailState (m : Count) : trio.State := ⟨tail m,before _⟩
def FullLine (m : Count) := Result (line (inc m)) (peak m 0)

def seedArg (m : Count) := if m.pairs = 0 then carry m Lift.W else amount m
def first (m : Count) := psi z (seedArg m) z
def diag (m : Count) (n : Nat) := gamS z (peak m 0) (first m) n

theorem atomic (m : Count) : Atomic (line m) := by
  refine ⟨by simp [line,March.base],?_⟩
  rintro (_|i) hi hl
  · omega
  exact chain_floor 1 0 m (Nat.lt_of_succ_lt_succ hl)


theorem parent (k : Count) : par (cap (tail k) 2) 1 (tail k).length = some 0 := by
  let P := line k
  let N := cap (tail k) 2
  have ha : Atomic P := atomic k
  have hl : 0 < P.length := List.length_pos_iff.mpr ha.1
  have he : N = P ++ [(1,1,1),(2,1,0)] := by simp [N,cap,tail,P]
  have he0 : col N 0 = (0,0,0) := rfl
  have he1 : col N P.length = (1,1,1) := by rw [he];exact Blocks.col_right P [(1,1,1),(2,1,0)] 0
  have he2 : col N (P.length+1) = (2,1,0) := by rw [he];exact Blocks.col_right P [(1,1,1),(2,1,0)] 1
  have h1 : par N 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col he1,e0_of_col he0]
    refine ⟨hl,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ hj',he,List.take_left]
    exact ha.2 _ hj hj'
  have h2 : par N 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col he2,e0_of_col he1]
    exact ⟨by omega,by decide,fun j h h' => by omega⟩
  rw [show (tail k).length = P.length+1 by simp [tail,P]]
  change par N 1 (P.length+1) = _
  rw [par,h2,climb,if_neg (by rw [decide_eq_true_eq,e1_of_col he1,e1_of_col he2];omega),
    h1,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col he0,e1_of_col he2];decide)]

theorem cap_eq (k : Count) : line (inc k) = cap (tail k) 2 := after k

theorem cap_step (k : Count) (n : Nat) : expand (line (inc k)) (n+1) =
    tail k ++ liftBy 2 (expand (line (inc k)) n) := by
  have hs := std (inc k)
  rw [cap_eq] at hs ⊢
  exact Pier.cap_step (parent _) hs _


theorem tail_result (hb : Ready m) : Result (tail m) (seedArg m) := by
  by_cases hp : m.pairs = 0
  · rw [seedArg,if_pos hp]
    obtain ⟨j,n⟩ := m
    change n = 0 at hp
    subst n
    cases j with
    | zero => exact (Nat.lt_irrefl 0 hb.2).elim
    | succ j =>
      have he : plain j 1 = tail (start (j+1)) := by rw [plain_next,plain_zero];rfl
      have hv := plain_rows hb.1 (n:=1) (by rw [he];exact before _)
      rw [he] at hv;exact hv
  rw [seedArg,if_neg hp]
  have hv := hb.1;rw [BegunAt,if_neg hp] at hv;exact hv

theorem big (m : Count) : cof (peak m 0) = .big z := by
  rw [peak,carry,cof_app _ (show prior 0 ≠ z by decide)];rfl

theorem arg_seq (m : Count) (x : T) : fs (peak m 0) x = carry m (upper x) := by
  rw [peak,carry,fs_app _ (show prior 0 ≠ z by decide)];rfl

theorem seed (hb : Ready m) : SeedOK z (peak m 0) z (first m) := by
  have ht := (tail_result hb).1.seed.tree.data.2.2.ot
  have hs : Ramp.Soft (seedArg m) (peak m 0) := by
    refine ⟨?_,?_⟩
    · unfold seedArg
      split
      · exact (app_lt_app_left_iff _).mpr (show Lift.W < prior 0 by decide)
      exact (app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))
    intro u c _ _ g hg
    exact .inl (comps_lt ht _ (comps_mono (z_le _) hg)).le
  apply hs.seed (prior_ot _ _) (big m) le_rfl ht
  rw [arg_seq];unfold seedArg
  split
  · exact app_le_app_left _ (by decide)
  exact le_app_self _ _

theorem next_diag (m : Count) (n : Nat) : diag m (n+1) = psi z (carry m (upper (diag m n))) z := by
  rw [diag,gamS,arg_seq];rfl

theorem diag_ot (hb : Ready m) (n : Nat) : isOT (diag m n) = true :=
  gamS_ot (prior_ot _ _) (big m) (lt_irrefl' _) (seed hb) n

def Stage (m : Count) (M : Mat) (t : T) := M = tail m ∧ t = first m ∨ Represents m M t

theorem stage_tree (hb : Ready m) (h : Stage m D.1 t) (ho : isOT t = true) :
    Tree D.1 t ∧ Low.Range highM.1 D.1 := by
  rcases h with ⟨he,rfl⟩|⟨L,h,he,rfl⟩
  · rw [he];exact ⟨(tail_result hb).1.seed.tree,(tail_result hb).2⟩
  obtain ⟨hv,hr⟩ := resolve_deck hb h he ho
  exact ⟨hv.seed.tree,hr⟩

theorem next_stage (hb : Ready m) (j : Nat) (ht : Tree (expand (line (inc m)) (j+1)) (diag m j)) :
    Stage m (tail m ++ liftBy 2 (expand (line (inc m)) (j+1))) (diag m (j+1)) := by
  have hn : expand (line (inc m)) (j+1) ≠ [] := by rw [cap_step,tail];simp
  have ho := diag_ot hb (j+1)
  rw [next_diag] at ho ⊢
  have hv := (Valid.nil m).more ht hn (by rw [cost_nil];exact isOT_arg ho)
  refine .inr ⟨_,⟨hv,by simp⟩,?_,?_⟩
  · rw [deck_snoc]
    simp [tail,deck,unit,box,row,line,March.base]
  rw [term,cost_more,cost_nil];rfl

theorem line_solved (hb : Ready m) :
    Solved highM.1 (Stage m) (lineState (inc m)) (value m) := by
  obtain ⟨ht,hh⟩ := Nested.cap_tree (D := lineState (inc m)) (A := tail m) (e := 2)
    (H := Stage m) (cap_eq m) (parent m) (big m) (line_roots m)
    (seed hb) (.inl ⟨rfl,rfl⟩) (next_stage hb)
    (fun _ _ _ h ho => (stage_tree hb h ho).1)
  exact Scheme.cap_solved (line_read m).atomic.1 ht hh

theorem full_line (hb : Ready m) : FullLine m := by
  have hh := line_solved hb
  have hv : After.Base (line (inc m)) (peak m 0) :=
    read_base (line_read m) hh.1 (mass _ _).mem
  exact ⟨hv,extend_range hh (Low.Range.seed hv.seed) (Low.Range.refl _)
    (fun _ _ _ he ho => (stage_tree hb he ho).2)⟩

#print axioms full_line
end Ytosk.Inverse.Arch

