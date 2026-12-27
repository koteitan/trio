import Inverse.Scheme
/-! # The five kinds of expansions inside an ordinary child of a marked node -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}
open Normal (omega_psi omega_ot)
open Scheme (Solved Induct solved_seq moving_solved solve_cap)


theorem Row.copies (h : Row d L x) (n : Nat) : Row d (many L n) (mulT x n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have he : many L (n+1) = many L n ++ L := by simp [many,List.range_succ]
    rw [he,mulT_succ'];exact ih.append h

namespace Slot
variable (h : Slot P b A d F)
include h

theorem ground (ht : Tree M x) : Rep P b (A ++ liftBy d M) (F x) :=
  h.fill ⟨[],z,_,_,.nil,ht,rfl,rfl⟩

theorem mono : StrictMono F := by
  induction h with
  | root => exact fun _ _ he => wrap_lt _ he
  | child _ _ ih =>
    intro x y he
    exact ih (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(app_lt_app_left_iff _).mpr he⟩))

theorem successor (hn : D.1 ≠ []) (hr : Roots D.1 (F x)) (hs : SuccPath x)
    (hseq : ∀ n, ∃ j, n < j ∧ Rep P b (expand D.1 (n+2)) (F (fs x (natT j))))
    (ih : Induct (Rep P b) D) : Solved P (Rep P b) D (F x) := by
  have hc := (h.omega hs.cof 0).1
  apply solved_seq hn hr hc _ ih
  intro n
  obtain ⟨j,hj,hg⟩ := hseq n
  have ho := omega_ot hr.ot hc j
  rw [(h.omega hs.cof j).2] at ho
  rw [(h.omega hs.cof n).2]
  exact ⟨_,hg,ho.1,(h.mono (hs.fs_mono_nat' hj)).le,ho.2⟩

theorem active (hg : Normal.Active 0 d M y) (hd : D.1 = A ++ M)
    (hr : Roots D.1 (F (node 0 y))) (ih : Induct (Rep P b) D) :
    Solved P (Rep P b) D (F (node 0 y)) := by
  obtain ⟨hg,k,i,e,B,t,v,u,hs,hl,hg',_,hu⟩ := hg
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hg'
  have hseed := hs.seed hl (hg'.ot_node hg.ot)
  have hw := (h.diag hg' z).1
  have hn : D.1 ≠ [] := by obtain ⟨_,_,he,_⟩ := hg;rw [hd,he];simp
  apply solved_seq hn hr hw.cof_omega _ ih
  intro n
  obtain ⟨j,hj,R,hr',he⟩ := hu n
  have hlo := hw.fs_le_fsD (Interval.gam_lower hg'.node.2 (node k v) hj)
  obtain ⟨ho',hhi⟩ := fsD_seed hseed hw hr.ot j
  have he' : fsD (F (node 0 y)) (gamS (idx k) t (node k v) j) =
      F (node 0 (fsD y (Normal.index k t v j))) := by
    rw [(h.diag hg' _).2,node,fsD_psi hy hns];rfl
  rw [he'] at hlo ho' hhi
  rw [hd,he]
  exact ⟨_,h.piece hr',ho',hlo,hhi.1⟩

theorem plain_solved (ha : Atomic P) (hl : Lift.W ≤ b) (hg : Body (idx 0) (d+1) R y)
    (hd : D.1 = A ++ block 0 d R) (hr : Roots D.1 (F (node 0 y))) (ih : Induct (Rep P b) D) :
    Solved P (Rep P b) D (F (node 0 y)) := by
  have hs : standard (A ++ block 0 d R) := hd ▸ D.2
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  cases hg.focus hs with
  | empty =>
    apply solve_cap hd (h.located ha) h hl hr Step.leaf h.empty _ ih
    intro N x ht _ _
    rw [Normal.leaf_fs];exact h.ground ht
  | @branch k e B y hb hk =>
    obtain rfl : k = 0 := by omega
    have hh : Located (A ++ [(d,1,0)] ++ B) e := fun hs => locate_branch (B := A ++ [(d,1,0)]) hb (by
      intro L x hf
      rw [List.append_assoc,List.singleton_append]
      exact Located.child (r := 0) (h.located ha) (layout hf.word).lower) hs
    obtain ⟨v,hv,hg⟩ := drop_branch hb
    have he : D.1 = cap (A ++ [(d,1,0)] ++ B) e := by simpa [cap,block] using hd
    apply solve_cap he hh h hl hr hg _ _ ih
    · rw [List.append_assoc,List.singleton_append]
      exact h.plain hv
    intro N x ht hx ho
    have hy : y ≠ z := by intro hy;have := hb.data.2.1;rw [hy] at this;contradiction
    rw [node,fs_psi_pass hy hb.data.2.1 (Hole.idx_pos _)] at ho ⊢
    rw [List.append_assoc,List.append_assoc,List.singleton_append]
    exact h.plain (hb.fill_zero ht hx (h.arg_ot ho))
  | active hg => exact h.active hg hd hr ih
  | @changing B M e x y hc ht hm hz =>
    have hx : cof (node 0 y) = .omega := (omega_psi _ hc.limit 0).1
    apply moving_solved (A := A ++ block 0 d B) (d := e) _ ht hm hz _ hr ih
    · refine ⟨hc.pos,(h.omega hx 0).1,?_⟩
      intro n N hg
      rw [(h.omega hx _).2,node,(omega_psi _ hc.limit _).2,List.append_assoc,block,List.cons_append]
      exact h.plain (hc.move n hg)
    simpa [block] using hd
  | tip hh =>
    obtain ⟨Q,v,rfl,hv,he⟩ := hh
    apply h.successor hn hr (.base (fun h => (show one ≠ z by decide) (app_eq_z h).2)
      (isSucc_succ _)) _ ih
    intro n
    rw [hd,he]
    refine ⟨n+2,by omega,?_⟩
    rw [node,fs_succ_arg]
    exact h.fill ((Row.plain .nil hv).copies _).line
  | repeating hh =>
    apply h.successor hn hr (.arg hh.1.ne_z' hh.1.not_succ hh.1) _ ih
    intro n
    obtain ⟨j,Q,hj,hq,_,he⟩ := hh.2 n
    refine ⟨j,by omega,?_⟩
    rw [hd,block,← List.singleton_append,← List.append_assoc,he,List.append_assoc,
      List.singleton_append,node,(omega_psi _ hh.1.cof _).2]
    exact h.plain hq


theorem mark_end (hd : D.1 = A ++ marked 0 d []) (hr : Roots D.1 (F (node 0 Lift.W)))
    (ih : Induct (Rep P b) D) : Solved P (Rep P b) D (F (node 0 Lift.W)) := by
  have hc : cof (node 0 Lift.W) = .omega := rfl
  have hh := (h.omega hc 0).1
  have hf (n : Nat) : fs (F (node 0 Lift.W)) (natT n) = F (node 0 (Om (natT n))) := by
    have he : fs wT (natT n) = natT n := by
      rw [show fs wT (natT n) = mulT one n from fs_succ_arg z z n]
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (psi z z) ih
    rw [(h.omega hc _).2,show fs (node 0 Lift.W) (natT n) = node 0 (Om (fs wT (natT n))) from rfl,he]
  apply solved_seq (by rw [hd];simp [marked]) hr hh _ ih
  intro n
  have hp := h.pos
  cases d with
  | zero => omega
  | succ d =>
    have ho := omega_ot hr.ot hh (n+2)
    rw [hf] at ho
    rw [hd,expand_mark,hf]
    refine ⟨_,?_,ho.1,?_,ho.2⟩
    · have hg := (Normal.stair_piece n).lift d
      rw [Nat.add_comm 1 d] at hg
      exact h.piece hg
    apply h.mono.monotone
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inl (Strip.mono (by omega)))⟩)).le

theorem mark_tip (hf : Row (d+1) L x) (ht : Tree M y) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (hd : D.1 = A ++ marked 0 d (L ++ liftBy (d+1) M))
    (hr : Roots D.1 (F (node 0 (app Lift.W (app x y))))) (ih : Induct (Rep P b) D) :
    Solved P (Rep P b) D (F (node 0 (app Lift.W (app x y)))) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [marked]
  have ho := isOT_app_right (isOT_arg (h.arg_ot hr.ot))
  have he := Groups.successor ht hm hz
  rw [he,← app_assoc,← app_assoc] at hr ⊢
  apply h.successor hn hr (.base (fun h => (show one ≠ z by decide) (app_eq_z h).2)
    (isSucc_succ _)) _ ih
  intro n
  refine ⟨n+2,by omega,?_⟩
  have hd' : D.1 = A ++ (d,1,0)::(d+1,2,1)::L ++ liftBy (d+1) M := by
    simpa [marked] using hd
  rw [hd',duplicate_at (r := 0) _ hf ht hm hz ho,node,fs_succ_arg,app_assoc]
  exact h.fill ((Row.mark .nil hf (ht.child hm 1).1).copies _).line

end Slot
#print axioms Slot.plain_solved
#print axioms Slot.mark_tip
end Ytosk.Inverse.Badge
