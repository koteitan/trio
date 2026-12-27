import Inverse.NestedRoot

/-! # Inversion and rank preservation through psi_0(psi_omega(Omega_2)) -/
namespace Ytosk.Inverse.Alternating
open T Levels Forest
open Stack (Tree Roots)
open Normal (omega_ot feed Frame)
open Mountain (upper)
open Nested (Run Rep Bundle)
open Pier (endArg)
open Witness (highM)

theorem first_rep (n : Nat) :
    Rep Beacon.summit.1 endArg (expand summit.1 (n+2)) (fs (ceiling endArg) (natT (n+1))) := by
  have hh : isOT (node 0 (upper (tower (n+1)))) = true := tower_ot (n+2)
  have hu : Run endArg (idx 0) 2 ((2,2,1)::stripe 3 (n+1))
      (upper (tower (n+1))) (upper (tower (n+1))) :=
    Bundle.nil.attach (stripe_run endArg (n+1) 3).body (isOT_arg hh) 0
  have hl : endArg < upper (tower (n+1)) :=
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)⟩)
  have he : psi z (feed z z 0 (upper (tower (n+1)))) z = fs (ceiling endArg) (natT (n+1)) := by
    rw [start.fs,result,if_pos hl]
    have hx := normalize (b := z) hh hh
    rw [result,if_pos ((z_le _).trans_lt hl)] at hx
    exact hx
  have hf : Frame z endArg z 0 (upper (tower (n+1))) :=
    ⟨hh,by rw [he];exact (omega_ot start.ot (cof_ceiling _) _).1,start.args hh (under _).le,
      hh,fun h => (h rfl).elim,fun _ _ _ he => (show z ≠ idx 0 by decide) he |>.elim⟩
  refine ⟨_,_,(Run.front (d := 1) rfl hu.body hl hf).body,?_,he.symm⟩
  change expand (limit Beacon.summit.1) _ = _
  rw [expand_limit,stripe_succ];rfl

theorem first_tree (n : Nat) :
    Tree (trio.step summit (n+2)).1 (fs (ceiling endArg) (natT (n+1))) :=
  (Nested.resolve (D := trio.step summit (n+2)) start.toBase (first_rep n)
    (omega_ot start.ot (cof_ceiling _) _).1).1

theorem summit_tree : Tree summit.1 (ceiling endArg) := by
  have hn : summit.1 ≠ [] := by decide
  apply Woods.cofinal_tree hn (data start summit.2).2.2.1
  · intro n
    have he := (Woods.tree_lt (first_tree n) (first_tree (n+1))).mpr (fs_mono endArg (n+1))
    exact ⟨trio.step summit (n+3),(BMRank.le (expansion_reach summit (by omega))).trans_lt he,
      BMRank.decrease ⟨hn,_,rfl⟩,_,first_tree (n+1),(omega_ot start.ot (cof_ceiling _) _).2⟩
  intro x hx hl
  obtain ⟨n,he⟩ := fs_cof_omega _ start.ot (cof_ceiling _) _ hx hl
  exact ⟨trio.step summit (n+2),BMRank.decrease ⟨hn,_,rfl⟩,_,first_tree n,he.trans (fs_mono _ _)⟩

theorem summit_range : Low.Range Beacon.summit.1 summit.1 := by
  intro E hc hp he
  rcases (Criterion.lex_le (A := E) (B := summit) he).eq_or_lt with hh|hh
  · rw [Common.injective hh]
    exact ⟨by unfold Certified;rw [summit_tree.eval];exact summit_tree,(data start summit.2).2.1⟩
  rw [BMRank.eqn summit (by decide),Ordinal.lt_iSup_iff] at hh
  obtain ⟨n,hg⟩ := hh
  exact Nested.range (D := trio.step summit (n+2)) start.toBase (first_rep n)
    (omega_ot start.ot (cof_ceiling _) _).1 E hc hp
    (Criterion.not_lex ((Order.lt_succ_iff.mp hg).trans (BMRank.le (expansion_reach summit (by omega)))))

theorem through_summit : Low.Range highM.1 summit.1 := Beacon.full_range.trans summit_range

#print axioms summit_tree
#print axioms through_summit
end Ytosk.Inverse.Alternating

namespace Ytosk.Inverse.AlternatingCut
open T Relation Forest Graft Witness
open Stack (Tree Roots)
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {M : Mat} {A : trio.State} {a : exbOT.State}



abbrev summit := Alternating.summit
def ceiling := psi z Alternating.apex z
theorem summit_tree : Stack.Tree summit.1 ceiling := Alternating.summit_tree
theorem full_range : Low.Range highM.1 summit.1 := Alternating.through_summit

def path := [1,1,2,2,2,2,1,1,2,2,1,1,2,1,2]

def segment := summit_tree.cut

theorem domain (a : exbOT.State) :
    segment.Below a ↔ readTerm a.1 ≤ ceiling := by
  change readTerm a.1 ≤ evaluate summit.1 ↔ _
  rw [summit_tree.eval]

theorem includes {A : trio.State} (h : PierCut.segment.Inside A) : segment.Inside A := by
  have he : TRIO.seqlex PierCut.summit.1 summit.1 := by
    change TRIO.seqlex (Badge.base Beacon.summit.1 ++ [(3,1,0)]) (Badge.base Beacon.summit.1 ++ [(3,2,0)])
    rw [TRIO.seqlex_append_cancel];simp [TRIO.seqlex,TRIO.collt]
  exact h.trans (BMRank.rank_lt_iff.mp (Peel.lex.mpr he)).to_reflTransGen

theorem contains_high : segment.Inside highM := includes PierCut.contains_high

theorem extends_pier {a : Term} (h : PierCut.segment.run? a = some M) :
    segment.run? a = some M := by
  obtain ⟨⟨A,e,ha⟩,hv⟩ := PierCut.segment.run_iff.mp h
  exact segment.run_iff.mpr ⟨⟨A,e,includes ha⟩,hv⟩

theorem run_top : segment.run? (writeTerm ceiling) = some summit.1 := by
  refine segment.run_iff.mpr ⟨⟨segment.last,rfl,.refl⟩,?_⟩
  rw [read_write]; exact Tower.val summit_tree

def goals := segment.goals contains_high
  "extended Buchholz through psi_0(psi_omega(Omega_2))"
  "拡張ブーフホルツの psi_0(psi_w(W_2)) 以下"
  "standard BM4 matrices through (000)(111)(210)(110)(221)(320)"
  "(000)(111)(210)(110)(221)(320) 以下の標準行列 (BM4)"

def goalsAll := segment.goalsAll contains_high goals.sourceEn goals.sourceJa

theorem run_iff {a : Term} : segment.run? a = some M ↔
    Std M ∧ M ≠ SRO ∧ ¬ TRIO.seqlex summit.1 M ∧ Val M (readTerm a) :=
  segment.run_lex contains_high

open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal

theorem rank_val (a : segment.terms.State) :
    Rewrite.rank (bmsAllL_wf 2) (segment.toAll a) = Term.val a.1.1 :=
  segment.rank_val_all a

theorem run_iff_rank (a : exbOT.State) (A : trio.State)
    (h : readTerm a.1 ≤ ceiling ∨ ¬ TRIO.seqlex summit.1 A.1) :
    segment.run? a.1 = some A.1 ↔ Rewrite.rank (bmsAllL_wf 2) (embed A) = Term.val a.1 :=
  segment.run_iff_rank a A (h.imp (domain a).mpr (segment.inside_iff contains_high A).mpr)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem route_checked : Search.route summit.1 ceiling SRO path = true := by decide

theorem succeeds (x : segment.terms.State) :
    ∃ k, search x.1 k = some (segment.convert x).1.1 := by
  have hc : Search.route segment.last.1 (evaluate segment.last.1) SRO path = true := by
    change Search.route summit.1 (evaluate summit.1) _ _ = true
    rw [summit_tree.eval]; exact route_checked
  exact (Search.traverse segment x contains_high .sro hc).2

theorem agrees (ha : readTerm a.1 ≤ ceiling) :
    ∃ k, ∀ l ≥ k, search a l = some (Common.convert a).1 := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : Common.convert a = (segment.convert x).1 :=
    (Common.agrees_with_cut segment (segment.run_spec x)).2
  refine ⟨k,fun l hl => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [he]
  exact searchFrom_mono hk d

theorem search_iff (ha : readTerm a.1 ≤ ceiling) :
    (∃ k, search a k = some M) ↔ segment.run? a.1 = some M := by
  let x : segment.terms.State := ⟨a,(domain a).mpr ha⟩
  obtain ⟨k,hk⟩ := succeeds x
  have he : segment.run? a.1 = some (segment.convert x).1.1 := segment.run_spec x
  rw [he,Option.some.injEq]
  exact ⟨fun ⟨_,h⟩ => Search.stable hk h,fun h => ⟨k,h ▸ hk⟩⟩

theorem exact_below (ha : readTerm a.1 ≤ ceiling) : Search.Exact a := by
  obtain ⟨k,hk⟩ := agrees ha
  exact ⟨k,_,hk k le_rfl,segment.rank_of_run ((search_iff ha).mp ⟨_,hk k le_rfl⟩)⟩

theorem test_below (h : Criterion.Hit a A) (ha : readTerm a.1 ≤ ceiling) :
    Criterion.Test a A := by
  refine Criterion.of_exact ((bm4_rank A).trans ((run_iff_rank a A (.inl ha)).mp
    ((search_iff ha).mp h))) ?_
  intro b hb
  exact exact_below (((read_lt _ _).mpr hb).le.trans ha)

theorem exact_iff : Complete ↔ ∀ a : exbOT.State, ceiling < readTerm a.1 → Search.Exact a := by
  constructor
  · intro h a _
    obtain ⟨k,hk⟩ := Search.complete_iff.mp h a
    exact ⟨k,_,hk,(bm4_rank _).symm.trans (Common.rank_convert ((Common.convert_iff.mp h).1 _))⟩
  intro h
  apply PierCut.exact_iff.mpr
  intro a _
  rcases le_or_gt (readTerm a.1) ceiling with hl|hl
  · exact exact_below hl
  exact h a hl




theorem run_tower (n : Nat) :
    segment.run? (writeTerm (psi z (Mountain.upper (Alternating.tower (n+1))) z)) =
      some (expand summit.1 (n+2)) := by
  refine segment.run_iff.mpr ⟨⟨trio.step summit (n+2),rfl,.single ⟨by change summit.1 ≠ [];decide,n+2,rfl⟩⟩,?_⟩
  rw [read_write,← Alternating.summit_child]
  exact evaluate_val (trio.step summit (n+2)).2.1 (trio.step summit (n+2)).2.2

theorem rank_inverse_iff_above : Complete ↔ segment.Above :=
  segment.rank_inverse_iff_above contains_high

#print axioms rank_val
#print axioms search_iff
#print axioms exact_iff
#print axioms run_tower
#print axioms full_range
#print axioms rank_inverse_iff_above
end Ytosk.Inverse.AlternatingCut
