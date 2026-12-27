import Inverse.ClimbCut

/-! # Repetitions of (111) following (000)(111)(210) -/
namespace Ytosk.Inverse.Crest
open T Levels Forest Graft
open Stack (Tree Roots)
open Ramp
open Principal (standard)
open Mountain (tags tag_list pile bare_weight shelf upper)
open Witness (highM)
open Scheme (Solved solved_seq)
open BMRank (rank)
variable {P : Mat} {b : T} {k n : Nat} {D E : trio.State}

theorem tag_arg (s : After.Base P b) (hp : col P (P.length-1) = (1,1,1))
    (hs : standard (P ++ tags 1 0 k)) (ht : isOT (app b (pile k)) = true) :
    Snoc.arg (P ++ tags 1 0 k) = app b (pile k) := by
  let N := P ++ tags 1 0 k
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have ha := Seat.start hi s.seed.atomic List.take_left
  have hf : FinitePath N (valuation N) 0 := by
    intro q hq
    rw [Nat.eq_zero_of_le_zero hq.le,(consistent hs.1 hs.2 0 (ha.prev.trans_le ha.size)).2,
      vRhs,hi.r01 _ hi.e00,if_pos rfl];rfl
  have hw : Window N 1 P.length (tags 1 0 k ++ []) := ⟨by simp [N],by simp [N],by simp [N]⟩
  have hh : Badge.Reading 1 [] z := by simpa [lift_nil] using Badge.ground Normal.empty_tree 1
  have he : entry N 2 (P.length-1) = 1 := by
    rw [← entry_take _ _ (show P.length-1 < P.length by have := ha.prev;omega),
      show N.take P.length = P from List.take_left,e2_of_col hp]
  have hz : col N 0 = (0,0,0) := Principal.head ⟨_,hs⟩
  obtain ⟨hu,hp'⟩ := tag_list hh hw ha hz (fun i h => .inr (by rw [show i = P.length-1 by omega];exact he))
    hi (consistent hs.1 hs.2) hf
  rw [List.append_nil,app_z_right] at hu
  have hb : Boundary N P.length := by
    refine ⟨ha.prev,ha.size,by rw [upg,if_pos (.inr (.inl he))],?_,?_⟩
    · intro j c hj hl hg
      exact hp' j c hj (by simpa [N] using hl) hg
    intro j i hj hl hq
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
    have hk : u < k := by simpa [N] using hl
    have hc : col N (P.length+u) = (1,1,1) := by
      rw [show N = P ++ _ from rfl,Blocks.col_right]
      simp [tags,col,List.getD_eq_getElem?_getD,hk]
    have hv := hi.r0p _ _ hq
    rw [e0_of_col hc] at hv
    rcases lt_or_ge i P.length with hh|hh
    · left;by_contra hn
      have h0 := s.seed.atomic.2 i (Nat.pos_of_ne_zero hn) hh
      rw [← entry_take _ _ hh,List.take_left] at hv
      omega
    exact .inr hh
  have hq := prefix_terms hb List.take_left hs.1 hs.2 s.seed.tree.data.1 s.seed.tree.data.2.1
  have hx : isOT (app (sumN (Graft.terms P)) (pile k)) = true := by
    change isOT (app (Snoc.arg P) _) = true
    rw [s.eq];exact ht
  unfold Snoc.arg
  rw [Woods.split_children,List.map_append,hu,hq,← s.eq];exact fold hx

def summit : trio.State := ⟨Climb.summit.1 ++ [(2,0,0)],Locate.accepts_iff.mp (by decide)⟩
def ceiling := psi z (app ridge (upper one)) z
def line (k : Nat) := Climb.summit.1 ++ tags 1 0 k
def term (k : Nat) := psi z (snow k) z

theorem expand_summit (n : Nat) : expand summit.1 (n+1) = line n := by
  have hp : par summit.1 (TRIO.srow summit.1 (summit.1.length-1)) (summit.1.length-1) = some 3 := by decide
  rw [expand_eq_gexp _ _ (by decide) (by decide) hp]
  change TRIO.gexp summit.1 3 1 0 0 (n+1) = _
  have hg (j : Nat) : TRIO.gcopy summit.1 3 1 0 0 j = [(1,1,1)] := by
    simp [TRIO.gcopy];decide
  have hx (m : Nat) : (List.range m).flatMap (fun _ => [(1,1,1)]) = tags 1 0 m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Mountain.tags_next,← ih];rfl
  simp only [TRIO.gexp,TRIO.gcopies,hg,hx,Mountain.tags_next]
  rfl

def state (n : Nat) : trio.State :=
  ⟨line n,by rw [← expand_summit];exact (trio.step summit _).2⟩


theorem atomic (k : Nat) : Atomic (line k) := by
  refine ⟨by simp [line,Climb.summit,Beacon.summit_eq],?_⟩
  intro i hi hl
  change i < (Climb.summit.1 ++ tags 1 0 k).length at hl
  rw [List.length_append,Mountain.tags_len] at hl
  change i < 4+k at hl
  by_cases hh : i < 4
  · interval_cases i <;> exact Nat.zero_lt_succ _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hh)
  have hm : col (line k) (4+j) = (1,1,1) := by
    change col (Climb.summit.1 ++ _) (Climb.summit.1.length+j) = _
    rw [Blocks.col_right]
    simp [tags,col,List.getD_eq_getElem?_getD,show j < k by omega]
  rw [e0_of_col hm];decide

theorem start : After.Base Climb.summit.1 ridge := by
  refine ⟨⟨atomic 0,ClimbCut.summit_tree,by decide,?_⟩,by decide⟩
  intro q hq
  rw [List.mem_singleton.mp hq];decide

theorem line_arg (k : Nat) : Snoc.arg (line k) = snow k := by
  rw [snow_eq,bare_weight]
  exact tag_arg start (by decide) (state k).2 (by rw [← bare_weight,← snow_eq];exact snow_ot _)

theorem line_roots (k : Nat) : Roots (line k) (term k) := by
  have hs : standard (line k) := (state k).2
  have he := Snoc.root_formula (atomic k) hs.1 hs.2 (by rw [line_arg];exact snow_ot _)
  have hh := sp_fold (snow k) z (snow_root k (a := z) rfl)
  rw [sp_eq_spArg] at hh
  rw [line_arg,(psi.inj hh).2.1] at he
  change Roots _ (psi z (snow k) z)
  change (valuation (line k)).o 0 = psi z (snow k) z at he
  rw [← he]
  exact Forest.atom (consistent hs.1 hs.2) (atomic k) hs.1 hs.2 (by rw [he];exact snow_root _ rfl)

theorem line_part (k : Nat) : line k = Ramp.part 0 0 (rails k) := by
  simp [line,Climb.summit,Beacon.summit_eq,Ramp.part,rails,duo,TRIO.shiftr01,tags,List.replicate_succ]

theorem expand_line (k n : Nat) :
    expand (line (k+1)) (n+1) = line k ++ rows 1 0 k n := by
  have he := expand_part [] 0 0 (n+1) (rails k) (rails_ok _)
  rw [repeat_next] at he
  rw [show line (k+1) = line k ++ [(1,1,1)] by simp [line,tags,List.replicate_succ'],line_part k]
  exact he


theorem rep (k n : Nat) : Rep (line k) (snow k) (line k ++ rows 1 0 k (n+1))
    (psi z (shelf (cargo k) n (cargo k)) z) := by
  obtain ⟨_,hr⟩ := snow_climb (a := z) (r := 0) (d := 1) (k := k)
    (snow_root k rfl) (by decide) (.root (snow_root k rfl)) (.inr rfl) n .ridgeCase
  simp only [List.nil_append,Nat.zero_add] at hr
  rw [rows_end,Nat.zero_add]
  exact ⟨_,_,hr.body,by simp [lastRun],rfl⟩

theorem solve_line (h : After.Base (line k) (snow k)) :
    Solved (line k) (Rep (line k) (snow k)) (state (k+1)) (term (k+1)) := by
  have hc : cof (snow (k+1)) = .omega := by rw [snow_step,cof_app _ (by decide)];rfl
  apply Scheme.solved_seq (atomic _).1 (line_roots _) (Normal.omega_psi z hc 0).1
  · intro n
    change ∃ t, Rep _ _ (expand (line (k+1)) (n+2)) t ∧ _
    rw [expand_line]
    refine ⟨_,rep k n,snow_shelf_ot (snow_root k rfl) (.inr rfl),?_,?_⟩
    · rw [(Normal.omega_psi _ hc _).2,snow_step,fs_app _ (by decide),Mountain.fs_W]
      exact (wrap_lt _ (psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega : n < n+1))))).le
    rw [snow_step]
    exact wrap_lt _ (Normal.small_node n _)
  intro E _ _ he ho
  exact (resolve h he ho).1

theorem base (k : Nat) : After.Base (line k) (snow k) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    refine ⟨⟨atomic _,(solve_line ih).1,by rw [line_arg];exact snow_ot _,?_⟩,line_arg _⟩
    rw [line_arg]
    intro q hq
    exact (show Om one ≤ Lift.W by decide).trans ((snow_mass _).mem _ hq)

theorem line_tree (k : Nat) : Tree (line k) (term k) := (base k).seed.tree

theorem line_range (k : Nat) : Low.Range highM.1 (line k) := by
  induction k with
  | zero => exact ClimbCut.full_range
  | succ k ih =>
    intro E hc hp he
    by_cases hh : TRIO.seqlex (line k) E.1
    · rcases (Criterion.lex_le (A := E) (B := state (k+1)) he).eq_or_lt with hl|hl
      · rw [Common.injective hl]
        exact ⟨by change Tree (line (k+1)) (evaluate (line (k+1)));rw [(line_tree _).eval];exact line_tree _,(base (k+1)).seed.argOT⟩
      obtain ⟨B,hb,_,v,hv,ho⟩ := (solve_line (base k)).2 E hc.1 hh hl
      exact Ramp.range (D := B) (base k) hv ho E hc hh (Criterion.not_lex hb)
    exact ih E hc hp hh

theorem fs_ceiling (n : Nat) : fs ceiling (natT n) = term n := by
  have hc : cof (app ridge (upper one)) = .omega := rfl
  rw [ceiling,(Normal.omega_psi _ hc _).2,fs_app _ (by decide),
    show fs (upper one) (natT n) = pile n from fs_succ_arg wT z n,term,snow_eq,bare_weight]

theorem roots : Roots summit.1 ceiling := by
  have ha : Atomic summit.1 := by
    refine ⟨by decide,?_⟩
    intro i hi hl
    change i < 5 at hl
    interval_cases i <;> decide
  have hv : (valuation summit.1).o 0 = ceiling := by decide
  rw [← hv]
  exact Forest.atom (consistent summit.2.1 summit.2.2) ha summit.2.1 summit.2.2 (by rw [hv];decide)

def Lines (M : Mat) (t : T) := ∃ k, M = line (k+1) ∧ t = term (k+1)

theorem solved : Solved highM.1 Lines summit ceiling := by
  have hc : cof ceiling = .omega := rfl
  apply Scheme.solved_seq (by decide) roots hc
  · intro n
    rw [expand_summit,fs_ceiling]
    have hh := (Normal.omega_ot roots.ot hc (n+1)).2
    have hl := Nested.increasing hc (Nat.lt_succ_self n)
    dsimp only at hl
    rw [fs_ceiling] at hh
    rw [fs_ceiling,fs_ceiling] at hl
    exact ⟨_,⟨n,rfl,rfl⟩,snow_root _ rfl,hl.le,hh⟩
  rintro E _ _ ⟨k,he,rfl⟩ _
  rw [he];exact line_tree _

theorem summit_tree : Tree summit.1 ceiling := solved.1

theorem full_range : Low.Range highM.1 summit.1 := by
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,by decide⟩
  obtain ⟨B,hb,_,v,⟨k,hk,_⟩,_⟩ := solved.2 E hc.1 hp hh
  apply line_range (k+1) E hc hp
  rw [← hk]
  exact Criterion.not_lex hb

#print axioms line_tree
#print axioms summit_tree
#print axioms full_range
end Ytosk.Inverse.Crest

