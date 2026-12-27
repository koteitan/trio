import Inverse.NormalSpan

/-! # The full path above a positive diagonal, with cofinal bounds on actual expansions -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Groups (liftBy lift_shift)
variable {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N : Mat}

def Active (r d : Nat) (M : Mat) (y : T) : Prop :=
  Piece r d M y ∧ ∃ k i e A t v u, Start k i e A t v ∧
    u ≤ idx k ∧ DiagAt u t (idx k) (node r y) ∧ Tail (idx k) y ∧
    ∀ n, ∃ j ≥ n, ∃ R, Piece r d R (fsD y (index k t v j)) ∧
      ∀ P, expand (P ++ M) (n+2) = P ++ R

theorem Branch.active (h : Branch (k+1) (idx k) (d+1) A e y) :
    Active k d (block k d (A ++ [(e,k+2,0)])) y := by
  obtain ⟨v,hv⟩ := h.start
  obtain ⟨x,hx⟩ := h.full
  obtain ⟨ho,hc,ht⟩ := h.data
  have hn : y ≠ z := by intro e; rw [e] at hc; contradiction
  refine ⟨⟨_,_,rfl,hx,ho⟩,k,d,e,A,y,v,idx k,hv,le_rfl,.here hn hc (lt_irrefl' _),ht,?_⟩
  intro n
  obtain ⟨w,hw,he⟩ := hv.iterate (n+1)
  rw [gamS] at he
  refine ⟨n,le_rfl,_,?_,fun P => h.expand P _⟩
  rw [fsD_eq_fs hc,index,(psi.inj he).2.1]
  exact hw

theorem Piece.up (hp : Run (idx s) (d+1) L x b) (h : Piece r (d+1) M y)
    (hf : Frame (idx s) x b r y) :
    Piece s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨Q,w,rfl,hr,_⟩ := h
  exact ⟨_,_,rfl,hp.attach hr hf,hf.parent⟩

theorem Active.up (hp : Run (idx s) (d+1) L x b) (h : Active r (d+1) M y)
    (hf : Frame (idx s) x b r y) :
    Active s d (block s d (L++M)) (feed (idx s) b r y) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  obtain ⟨u',hl',hd'⟩ := hf.next_diag hd hl hy hns
  refine ⟨hg.up hp hf,k,i,e,A,t,v,u',hs,hl',hd',hf.tail ht hy hns,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  obtain ⟨l,hjl,hf',hh⟩ := hf.diagonal hs hd hl ht j
  refine ⟨l,hj.trans hjl,block s d (L++R),?_,?_⟩
  · rw [hh]; exact hr.up hp hf'
  intro P
  simpa [block,List.append_assoc] using he (P ++ block s d L)

theorem Active.bounds (h : Active r d M y) :
    cof (node r y) = .omega ∧ ∀ n, ∃ R w, Piece r d R w ∧
    (∀ P, expand (P ++ M) (n+2) = P ++ R) ∧
    fs (node r y) (natT n) ≤ node r w ∧ node r w < node r y := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,ht,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  refine ⟨hd.cof_omega,?_⟩
  intro n
  obtain ⟨j,hj,R,hr,he⟩ := hu n
  refine ⟨R,_,hr,he,?_⟩
  have hlo := hd.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) hj)
  have hhi := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hlo hhi
  exact ⟨hlo,hhi⟩

theorem Piece.before (h : Piece r d M y) : Before d M (node r y) := by
  obtain ⟨R,w,rfl,hr,ho⟩ := h
  have he := normalize r hr.ot
  rw [hr.read.2] at he
  intro Q t hq hot
  exact hr.records.cons hq he hot

theorem Piece.record (h : Piece r d M y) : Records d M (node r y) :=
  Before.end_nil h.before h.ot

#print axioms Branch.active
#print axioms Active.up
#print axioms Active.bounds
end Ytosk.Inverse.Normal
