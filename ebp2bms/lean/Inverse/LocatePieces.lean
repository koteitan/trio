import Inverse.LocateDown

/-! # Prefix values of chains of (211) blocks -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top F chunk push)
open Continuity Stack
open BMRank (rank)
variable {x : T}
open Groups (Small Placed Sound piece pieces arg label pack Bounded)
variable {L R : List (Mat × T)} {S : trio.State} {y : T}

theorem Line.add_last (hn : M ≠ []) (h : Line k (expand M 1))
    (hr : Readable M) (hl : evaluate M < top k) (hg : evaluate (expand M 1) < evaluate M) :
    Line k M := by
  have ht := List.length_pos_iff.mpr hn
  rw [expand_one] at h hg
  have he : (M.take (M.length-1)).length = M.length-1 := by simp
  constructor
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    simpa only [List.take_take,min_eq_left (show i ≤ M.length-1 by omega)] using h.read i (by omega)
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    simpa only [List.take_take,min_eq_left (show i ≤ M.length-1 by omega)] using h.small i (by omega)
  intro i hi
  rcases (show i+1 ≤ M.length from hi).eq_or_lt with hu|hu
  · rw [hu,List.take_length,show i = M.length-1 by omega];exact hg
  simpa only [List.take_take,min_eq_left (show i ≤ M.length-1 by omega),
    min_eq_left (show i+1 ≤ M.length-1 by omega)] using h.step i (by omega)

theorem piece_value (hp : Placed k L) (hs : standard (Groups.chain k L)) :
    evaluate (Groups.chain k L) = F k (omega (arg L)) := by
  by_cases hl : L = []
  · subst L
    rw [show Groups.chain k [] = Groups.stem k by simp [Groups.chain,pieces]]
    exact (Strip.stem_data k).2.2
  exact (Groups.data rfl hl hp.1 (hp.arg_small.1.outer hp.arg_small.2) hs.1 hs.2).2.2

theorem snoc_read (hp : Placed k L) (ht : Tree M x) (hx : Small k x)
    (he : N = Groups.chain k L ++ piece M) (hs : standard N) :
    Readable N ∧ evaluate N < top k := by
  have ha := hp.copies ht hx 1
  have hb : N = Groups.chain k (L ++ [(M,x)]) := by rw [Groups.snoc,he]
  have h := Groups.atomic hb (by simp) ha.1 hs.1 hs.2
  have hd := Groups.snoc_data hp ht hx he hs.1 hs.2
  have hv := Forest.atom (consistent hs.1 hs.2) h hs.1 hs.2 (by
    rw [hd.1];exact Groups.node_ot hp.arg_small.1 hx.power hx.positive)
  refine ⟨⟨hs,by rw [hv.value hs.1 hs.2];exact hv⟩,?_⟩
  rw [hd.2.2,Groups.node,Markers.top_eq]
  exact Markers.F_lt _ (Continuity.countable (hp.arg_small.1.plus hx.power).power.bound)

theorem piece_one (P : Mat) (hm : M ≠ []) :
    expand (P ++ piece M) 1 = P ++ piece (expand M 1) := by
  have := List.length_pos_iff.mpr hm
  rw [show P ++ piece M = (P ++ [(2,1,1)]) ++ TRIO.shiftr01 3 0 M by simp [piece]]
  rw [expand_one,expand_one,List.take_append]
  simp [piece,TRIO.shiftr01,List.map_take]
  rw [List.take_of_length_le (by simp;omega : (P ++ [(2,1,1)]).length ≤ P.length + M.length),
    show P.length+M.length-(P.length+1) = M.length-1 by omega,List.append_assoc]
  rfl

theorem snoc_line {M : Mat} {x : T} (hp : Placed k L) (ht : Tree M x) (hx : Small k x)
    (hl : Line k (Groups.chain k L)) (hs : standard (Groups.chain k L ++ piece M)) :
    Line k (Groups.chain k L ++ piece M) := by
  obtain ⟨hr,hu⟩ := snoc_read hp ht hx rfl hs
  refine Line.add_last (by simp [piece]) ?_ hr hu ?_
  all_goals
    by_cases hm : M = []
    · subst M
      rw [show expand (Groups.chain k L ++ piece []) 1 = Groups.chain k L by
        simp [expand_one,piece,TRIO.shiftr01]]
      first | exact hl | (
        rw [piece_value hp hl.last.std,(Groups.snoc_data hp ht hx rfl hs.1 hs.2).2.2]
        have ha := hp.arg_small.1
        apply Markers.F_lt
        apply omega_lt_omega ha.ot (ha.plus hx.power).ot
        simpa using Ytosk.add_lt_add_left (arg L) hx.positive)
    have hh : standard (expand (Groups.chain k L ++ piece M) 1) :=
      ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [piece_one _ hm] at hh ⊢
    obtain ⟨ht',hv⟩ := ht.child hm 1
    have hy : Small k (evaluate (expand M 1)) := ⟨ht'.data.2.2.ot,hv.trans hx.bound⟩
  · exact snoc_line hp ht' hy hl hh
  rw [(Groups.snoc_data hp ht hx rfl hs.1 hs.2).2.2,(Groups.snoc_data hp ht' hy rfl hh.1 hh.2).2.2]
  exact Groups.node_lt hp.arg_small.1 hy.power hx.power (omega_lt_omega hy.ot hx.ot hv)
termination_by M.length
decreasing_by rw [expand_one,List.length_take];have := List.length_pos_iff.mpr hm;omega

theorem group_line (hp : Placed k L) (hs : standard (Groups.chain k L)) : Line k (Groups.chain k L) := by
  induction L using List.reverseRecOn with
  | nil =>
    rw [show Groups.chain k [] = Groups.stem k by simp [Groups.chain,pieces]]
    exact (Trace.initial (Nat.sub_le _ 1)).line
  | append_singleton L q ih =>
    obtain ⟨M,x⟩ := q
    have ht : Tree M x := hp.1 _ (List.mem_append_right _ List.mem_cons_self)
    have hx : Small k x := ⟨ht.data.2.2.ot,hp.2 _ (List.mem_append_right _ List.mem_cons_self)⟩
    have hp' : Placed k L := ⟨fun p h => hp.1 _ (List.mem_append_left _ h),
      fun p h => hp.2 _ (List.mem_append_left _ h)⟩
    rw [Groups.snoc] at hs ⊢
    exact snoc_line hp' ht hx (ih hp' (by simpa using Sibling.take (i := (Groups.chain k L).length) hs)) hs


namespace Trace

theorem earlier (h : Trace k (P ++ Q)) : Trace k P := by simpa using h.take P.length

theorem advance (h : Trace k P) (hn : P ≠ []) (hb : Remaining.At P)
    (ha : ∀ n, Line k (expand P (n+2))) (m : Nat) : Trace k (expand P m) := by
  have h1 : Trace k (expand P 1) := by rw [expand_one];exact h.take _
  by_cases hl : live P
  · cases m with
    | zero =>
      obtain ⟨L,he⟩ := expansion_prefix P (show 0 ≤ 1 by omega)
      rw [he] at h1;exact h1.earlier
    | succ m =>
      cases m with
      | zero => exact h1
      | succ m =>
        refine h.expandAt hn hl _ (ha m) ?_
        obtain ⟨n,he,_,hd⟩ := hb.2 m
        rcases he.eq_or_lt with rfl|he
        · exact hd
        obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
        have hu := Cursor.growth h.line.last.std.1 hl he
        dsimp only at hu
        have hi := (ha j).inc hu
        rw [Cursor.keep he.le le_rfl,List.take_length] at hi
        exact hi.trans hd
  rw [expand_zero_last hn (not_not.mp hl)];exact h.take _

theorem piece_children (h : Trace k (Groups.chain k L ++ piece M)) (hp : Placed k L)
    (ht : Tree M x) (hx : Small k x) (hm : M ≠ []) (n : Nat) :
    Trace k (expand (Groups.chain k L ++ piece M) n) := by
  have hs := h.line.last.std
  have hs' (n : Nat) : standard (expand (Groups.chain k L ++ piece M) n) :=
    ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  by_cases hz : col M (M.length-1) = (0,0,0)
  · refine h.advance (by simp [piece]) (Groups.succ_case hp ht hx hm hz rfl hs.1 hs.2) ?_ n
    intro j
    obtain ⟨ht',he⟩ := ht.child hm 1
    have hy : Small k (evaluate (expand M 1)) := ⟨ht'.data.2.2.ot,he.trans hx.bound⟩
    have hh := hp.copies ht' hy (j+2)
    have hu : expand (Groups.chain k L ++ piece M) (j+2) =
        Groups.chain k (L ++ List.replicate (j+2) (expand M 1,evaluate (expand M 1))) := by
      rw [Groups.piece_zero _ hm hz,Groups.chain_append]
      simp [pieces,List.flatMap_replicate]
    rw [hu];exact group_line hh (hu ▸ hs' (j+2))
  refine h.advance (by simp [piece]) (Groups.limit_case hp ht hx hm hz rfl hs.1 hs.2) ?_ n
  intro j
  obtain ⟨ht',he⟩ := ht.child hm (j+2)
  have hy : Small k (evaluate (expand M (j+2))) := ⟨ht'.data.2.2.ot,he.trans hx.bound⟩
  have hh := hs' (j+2)
  rw [Groups.piece_step (M := M) _ (Peel.move ht.cut.last hm hz)] at hh ⊢
  exact snoc_line hp ht' hy h.earlier.line hh

theorem piece_down (h : Trace k (Groups.chain k L ++ piece D.1)) (hp : Placed k L)
    (ht : Tree D.1 x) (hx : Small k x) (hr : rank E ≤ rank D) :
    Trace k (Groups.chain k L ++ piece E.1) := by
  induction D using WellFounded.induction bm4_wf generalizing x with
  | h D ih =>
    rcases hr.eq_or_lt with he|hr
    · rwa [Common.injective he]
    have hm : D.1 ≠ [] := by intro e;rw [BMRank.empty e] at hr;exact not_lt_zero hr
    have step (n : Nat) (hu : rank E ≤ rank (trio.step D n))
        (hh : expand (Groups.chain k L ++ piece D.1) n = Groups.chain k L ++ piece (expand D.1 n)) :
        Trace k (Groups.chain k L ++ piece E.1) := by
      obtain ⟨ht',he⟩ := ht.child hm n
      exact ih _ ⟨hm,n,rfl⟩ (hh ▸ h.piece_children hp ht hx hm n) ht'
        ⟨ht'.data.2.2.ot,he.trans hx.bound⟩ hu
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · exact step 1 (Criterion.lex_le (Peel.at_zero (Peel.lex.mp hr) hm hz)) (piece_one _ hm)
    rw [BMRank.eqn D hm,Ordinal.lt_iSup_iff] at hr
    obtain ⟨n,hn⟩ := hr
    exact step n (Order.lt_succ_iff.mp hn) (Groups.piece_step _ (Peel.move D hm hz) n)

#print axioms group_line
#print axioms piece_children
#print axioms piece_down
end Trace
end Ytosk.Inverse.Locate
