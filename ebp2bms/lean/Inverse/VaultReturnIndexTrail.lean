import Inverse.VaultReturnTripleBalance

/-! # Retain the source bound throughout a finite run of upgraded siblings -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T}

inductive IndexTrail (M : Mat) (x b i a : Nat) : Nat → Nat → Prop
  | last {m : Nat} (bound : IndexBounds M x b i a m) : IndexTrail M x b i a m m
  | more {m z : Nat} (bound : IndexBounds M x b i a m)
      (left : Triple M (x+m)) (source : Triple M (i+m)) (right : Triple M (a+m))
      (next : IndexTrail M x b i a (m+3) z) : IndexTrail M x b i a m z

theorem IndexTrail.bound (f : IndexTrail M x b i a m j) : IndexBounds M x b i a m := by
  cases f with
  | last b | more b => exact b

structure BumpEnd (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (x b i a r u m j : Nat) : Prop where
  trail : IndexTrail M x b i a m j
  frame : Broad.LowFrame M p n rk x b a r u j
  balance : BumpBalance M x b a u j
  shape : Shallow M x u j
  source : i+j ∈ children M i
  small : rk false (i+j) < rk true i

set_option maxHeartbeats 1300000 in
theorem index_trail (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (empty : CL (M.take (a+u)) (a+m) = []) :
    ∃ z, m ≤ z ∧ BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u m z := by
  have ne := Broad.OldSlot.no_visible H hv ht h hh ctx rise eq last v hz gap slot empty
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have hl : d+t+1 < M.length := by omega
  have br := rise.branch H.std hz
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have abs := (path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at abs
  have ch := slot.left_child
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  have step := Broad.Chase.branchStep H.std hv h g rise ctx.small path gap.same gap.size.le v.long root
  have run := slot.index_slot H hv h hh hr gap v.len hl ne

  have := gap.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have sm := last.path.rank.trans_lt ctx.small
  obtain ⟨r',t',replay,_⟩ := Broad.Chase.replay H.std hv h g rise ctx.small last.path
  have len := replay.toFit.maximal v.start il.le
  have ot := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  have base := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  rw [eq] at base
  suffices ∀ z q, u ≤ q+z → m ≤ q → IndexSlot M rk (d+s) (d+t+1) a u q →
      i+q ∈ children M i → rk false (i+q) < rk true i →
      ∃ e, q ≤ e ∧ BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u q e by
    exact this u m (by omega) le_rfl run (cl_mem_children slot.first)
      ((h.rank _ (mem_children (cl_mem_children slot.first)).2).1.trans (rank_at_child h slot.first))
  intro z
  induction z with
  | zero => intro q l _ f;have := f.inside;omega
  | succ z ih =>
    intro q l mq f src small
    rcases f.shape H.std hv gap br v.target v.len hl step with low|⟨tr,lt⟩
    · obtain ⟨e,cut⟩ := Broad.LowIndex.cut H hv ht h hh ctx rise eq last v hz gap low slot mq sharp
      have frame := cut.frame
      have bal := balance_bumps H hv h hh ctx rise eq last v hz gap slot sharp frame mq
      have sh := frame.shallow H hv h hh slot mq hr
        (fun g' lt sm' => sharp g' lt ((sm'.trans f.small).trans_le path.rank)) bal
      exact ⟨q,le_rfl,.last ⟨f.equal H.std hv h hr br v.target v.len hl gap.size abs bal,
        balanced_source H hv h hh ctx rise eq last v hz gap slot sharp frame mq src (small.trans sm)⟩,
        frame,bal,sh,src,small⟩
    have next := f.advance H.std hv h hh hr v.finish.toFit gap br v.target zero last.heart.bottom
      v.len hl abs tr lt
    have := next.inside
    have left := gap.same.triple H.std (by omega) lt f.right
      (by have := (v.target.high _ f.right (by omega)).1;omega) tr
    have other := replay.toFit.forward_triple H.std (by omega : q+2 < t') f.left
      (by have := (br.high _ f.left (by omega)).1;omega) left
    obtain ⟨src',small',one⟩ := other.read_next H.std h hh v.source src last.heart.zero il sm small next.inside
    have two := (tr.read_next H.std h hh v.target f.right last.heart.bottom gap.size hr f.small next.inside).2.2
    obtain ⟨e,le,tail⟩ := ih (q+3) (by omega) (by omega) next src' small'
    have bound := tail.trail.bound.back H.std hv (by simpa using br) hl zero f.left left
      (by omega) base ot abs f.above one two
    exact ⟨e,by omega,.more bound left other tr tail.trail,tail.frame,tail.balance,tail.shape,tail.source,tail.small⟩



variable {z' : Nat}

theorem BumpEnd.leaf (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true)
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (end' : BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u m z')
    (empty : CL (M.take (a+u)) (a+m) = []) :
    d+s+u ∈ children M (d+s+z') ∧ entry M 2 (d+s+u) = 0 := by
  rcases end'.shape with child|leaf
  case inr => exact leaf
  have := slot.inside
  have := slot.pos
  have := gap.size
  have := last.heart.before
  have path := last.path.move last.toVisit
  have sm := path.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have frame := end'.frame
  have gain := slot.direct_gain H hv h hh last v gap child frame.size frame.source sm prev
  have nil : CL M (a+m) = [] := by
    by_contra ne
    have deep := growing_list H.std hv (by omega : a+m < a+u) gap.size
      (by rwa [empty] : CL M (a+m) ≠ CL (M.take (a+u)) (a+m))
    exact not_anc_sib slot.left_child child (by omega) (high_ancestor gap slot.inside deep)
  rw [(output h hh (by omega) ((rank_at_child h slot.first).trans (last.path.rank.trans_lt ctx.small))).1,
    (output h hh (by omega) ((rank_at_child h slot.second).trans sm)).1,nil,
    ← end'.trail.bound.eq] at gain
  rcases psi_lt_psi_z_iff.mp gain with lt|⟨_,lt⟩
  · exact (lt.not_ge end'.trail.bound.le).elim
  exact ((z_le _).not_gt lt).elim

#print axioms index_trail
#print axioms BumpEnd.leaf
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
