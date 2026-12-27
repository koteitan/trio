import Inverse.MountainCut

/-! # The interval ending at (000)(111)(200) -/
namespace Ytosk.Inverse.Parade
open T Levels Forest Mountain Relation Graft
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Witness (highM)
open Scheme (Solved solved_seq)
open BMRank (rank)
variable {k n : Nat} {D E : trio.State}

def line (k : Nat) := band 0 0 k
def term (k : Nat) := psi z (pile k) z
def ceiling := psi z (psi wT one z) z

def summit : trio.State :=
  trio.step (trio.step (trio.step (trio.step (trio.step (Snoc.first 1) 1) 2) 1) 2) 1

theorem summit_eq : summit.1 = [(0,0,0),(1,1,1),(2,0,0)] := by decide

theorem expand_summit (n : Nat) : expand summit.1 n = line n := by
  have hp : par summit.1 (TRIO.srow summit.1 (summit.1.length-1)) (summit.1.length-1) = some 1 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp summit.1 1 1 0 0 n = _
  have hg (j : Nat) : TRIO.gcopy summit.1 1 1 0 0 j = [(1,1,1)] := by
    simp [TRIO.gcopy];decide
  simp [TRIO.gexp,TRIO.gcopies,hg,line,band,tags,show summit.1.take 1 = [(0,0,0)] by decide]

  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,List.replicate_succ,← ih];rfl

def state (n : Nat) : trio.State :=
  ⟨line n,by rw [← expand_summit];exact (trio.step summit _).2⟩

theorem line_atomic (k : Nat) : Atomic (line k) := by
  refine ⟨by simp [line,band],?_⟩
  rintro (_|i) hi hl
  · omega
  have hh : i < k := by simpa [line,band] using hl
  simp [entry,line,band,tags,List.getD_eq_getElem?_getD,hh]

theorem pile_ot (k : Nat) : isOT (pile k) = true :=
  isOT_mulT (by decide : isOT Lift.W = true) ⟨_,_,rfl⟩ k

theorem line_arg (k : Nat) : Snoc.arg (line k) = pile k := by
  have hs : standard (line k) := (state k).2
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have ha : Seat (line k) 0 1 1 :=
    Seat.start (P := [(0,0,0)]) hi (by
      refine ⟨by decide,?_⟩;intro i hi hl;change i < 1 at hl;omega) rfl
  have hf : FinitePath (line k) (valuation (line k)) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le,(consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl];rfl
  have hw : Window (line k) 1 1 (tags 1 0 k ++ []) := by
    refine ⟨by simp [line,band,Nat.add_comm],?_,by simp [line,band,Nat.add_comm]⟩
    simp [line,band,Nat.add_comm]
  have h : Badge.Reading 1 [] z := by simpa [lift_nil] using Badge.ground Normal.empty_tree 1
  have he := (tag_list h hw ha rfl (fun _ h => .inl (Nat.succ.inj h).symm) hi (consistent hs.1 hs.2) hf).1
  rw [← hw.children_all ha rfl,app_z_right] at he
  rw [Snoc.arg,he]
  simpa [sumN_nil] using Graft.fold (l := []) (t := pile k) (by simpa [sumN_nil] using pile_ot k)

theorem term_ot (k : Nat) : isOT (term k) = true := by
  cases k with
  | zero => rfl
  | succ k => exact Pile.nodeOT ⟨_,rfl⟩ rfl

theorem line_roots (k : Nat) : Roots (line k) (term k) := by
  have hs : standard (line k) := (state k).2
  have he := Snoc.root_formula (line_atomic k) hs.1 hs.2 (by rw [line_arg];exact pile_ot k)
  have hh := sp_fold (pile k) z (term_ot k)
  rw [sp_eq_spArg] at hh
  rw [line_arg,(psi.inj hh).2.1] at he
  change Roots _ (psi z (pile k) z)
  change (valuation (line k)).o 0 = psi z (pile k) z at he
  rw [← he]
  exact Forest.atom (consistent hs.1 hs.2) (line_atomic k) hs.1 hs.2 (by rw [he];exact term_ot k)

theorem expand_line (k n : Nat) : expand (line (k+1)) (n+1) = line k ++ flight 1 1 k n := by
  have he := expand_band [] 0 0 k (n+1)
  rw [flight_next] at he
  exact he

theorem rep (k n : Nat) : Rep (line k) (pile k) (line k ++ flight 1 1 k (n+1))
    (psi z (ledge k n k) z) := by
  obtain ⟨_,hr⟩ := trail_run (pile k) z rfl (r := 0) (d := 1) (k := k) (by decide)
    (.root (term_ot k)) le_rfl n
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [flight_end]
  exact ⟨_,_,hr.body,rfl,rfl⟩

theorem solve_line (h : After.Base (line k) (pile k)) :
    Solved (line k) (Rep (line k) (pile k)) (state (k+1)) (term (k+1)) := by
  have hc := pile_cof k
  apply solved_seq (line_atomic _).1 (line_roots _) (Normal.omega_psi z hc 0).1
  · intro n
    change ∃ t, Rep _ _ (expand (line (k+1)) (n+2)) t ∧ _
    rw [expand_line]
    refine ⟨_,rep k n,ledge_ot rfl le_rfl _,?_,?_⟩
    · rw [(Normal.omega_psi _ hc _).2,pile_fs]
      exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    rw [pile,mulT_succ']
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ he ho
  exact (resolve h he ho).1


theorem base (k : Nat) : After.Base (line (k+1)) (pile (k+1)) := by
  induction k with
  | zero => exact ⟨Ridge.high.base.seed,rfl⟩
  | succ k ih =>
    refine ⟨⟨line_atomic _,(solve_line ih).1,by rw [line_arg];exact pile_ot _,?_⟩,line_arg _⟩
    rw [line_arg]
    intro q hq
    rw [summands_mulT ⟨_,_,rfl⟩ _ q hq];decide

theorem line_tree (k : Nat) : Tree (line k) (term k) := by
  cases k with
  | succ k => exact (base k).seed.tree
  | zero =>
    have ht := ((base 0).seed.tree.child (line_atomic 1).1 1).1
    rw [expand_line] at ht
    exact ht

theorem line_range (k : Nat) : Low.Range highM.1 (line (k+1)) := by
  induction k with
  | zero => intro E hc hp he; exact (he hp).elim
  | succ k ih =>
    intro E hc hp he
    by_cases hh : TRIO.seqlex (line (k+1)) E.1
    · rcases (Criterion.lex_le (A := E) (B := state (k+2)) he).eq_or_lt with hl|hl
      · rw [Common.injective hl]
        exact ⟨by change Tree (line (k+2)) (evaluate (line (k+2)));rw [(line_tree _).eval];exact line_tree _,(base (k+1)).seed.argOT⟩
      obtain ⟨B,hb,_,v,hv,ho⟩ := (solve_line (base k)).2 E hc.1 hh hl
      exact Mountain.range (D := B) (base k) hv ho E hc hh (Criterion.not_lex hb)
    exact ih E hc hp hh

theorem fs_ceiling (n : Nat) : fs ceiling (natT n) = term n := by
  have hc : cof (psi wT one z) = .omega := rfl
  rw [ceiling,(Normal.omega_psi _ hc _).2,show fs (psi wT one z) (natT n) = pile n from fs_succ_arg wT z n]
  rfl

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    rw [summit_eq]
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 3 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

def Lines (M : Mat) (t : T) := ∃ k, M = line (k+1) ∧ t = term (k+1)

theorem solved : Solved highM.1 Lines summit ceiling := by
  have hc : cof ceiling = .omega := rfl
  apply solved_seq (by decide) roots hc
  · intro n
    rw [expand_summit,fs_ceiling]
    have hh := (Normal.omega_ot roots.ot hc (n+2)).2
    rw [fs_ceiling] at hh
    exact ⟨_,⟨n+1,rfl,rfl⟩,term_ot _,(psi_lt_psi_z_iff.mpr (.inr ⟨rfl,pile_mono (by omega : n < n+2)⟩)).le,hh⟩
  rintro E _ _ ⟨k,he,rfl⟩ _
  rw [he];exact line_tree _

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  obtain ⟨B,hb,_,v,⟨k,hk,_⟩,_⟩ := solved.2 E hc.1 hp hh
  apply line_range k E hc hp
  rw [← hk]
  exact Criterion.not_lex hb

#print axioms line_tree
#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Parade
