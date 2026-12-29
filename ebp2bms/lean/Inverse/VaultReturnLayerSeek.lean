import Inverse.VaultReturnLayerFrame

/-! # Locating an index increase below a completed branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| LayerTransport.recheck [``PastNode.growth,
    ``PastNode.blocks_left, ``PastNode.blocks_right, ``PastNode.grand_rank]

namespace Layered
theorem PastNode.positive (hs : standard M)
    (f : StableFrame M x b a r u m) (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) : entry M 1 (a+l) ≠ 0 := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have pr : entry M 1 (a+l) ≠ 0 := by
    intro zero
    have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
    rw [(consistent hs.1 hs.2 _ (by omega : a+l < M.length)).2,vRhs,if_pos zero] at gain
    exact T.not_lt_z _ gain
  exact pr

theorem PastNode.parent (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l) (ne : m ≠ l)
    (pos : entry M 1 (x+l) ≠ 0) (top : entry M 2 (x+l) = 1) :
    ∃ t, par M 1 (x+l) = some (x+t) ∧ par M 1 (a+l) = some (a+t) ∧
      (valuation (M.take b)).v (x+t) = (valuation M).v (a+t) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨e,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
  have lt := par_lt _ _ _ _ hp
  have sub := anc0_of_par _ _ _ _ hp
  have pc := p1r_child X J sub lt hp (by omega) (fun j p eq => pt.nb j
    (by rw [par_take _ _ _ (by omega)];exact p)
    (by rw [col_take _ (by omega),bump_take _ (by have := par_lt _ _ _ _ p;omega),eq]))
  have path := anc0_par pt.path (by omega) pc
  have := path.le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  have peer := (f.gap.toLayer.parent_iff hs pt.old).mp hp
  refine ⟨t,hp,peer,?_⟩
  have nb : TNB (M.take (x+u)) (x+t) := by
    intro j p eq
    have bad : entry (M.take (x+u)) 2 (x+t) = 1 := e2_of_col eq
    rw [entry_take M 2 (by omega)] at bad
    exact par1_e2_ne_one X.loc.2.1 hp bad
  have bx := (bound _ path (by omega) nb).2
  rw [show x+t+(a-x)=a+t by omega] at bx
  have root := read_prefix hs hv (by omega : x+l < x+u) lt (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← read_prefix hs hv (by omega : x+l < b) lt f.size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))] at root
  rw [← read_prefix hs hv (by omega : a+l < a+u) (par_lt _ _ _ _ peer) f.gap.room.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact peer))]
  exact (root.symm.trans_le bx.le).antisymm bx.upper

theorem StableFrame.pull_forward (hs : standard M) (f : StableFrame M x b a r u m)
    (old : l+1 < u) (jump : upg M (a+l) = some (a+l+1)) :
    upg M (x+l) = some (x+l+1) ∧ TNB (M.take (x+u)) (x+l+1) := by
  have := f.len
  have := f.size
  have := f.gap.room
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨p,hp,hq,col',_⟩ := upg_spec jump
  have pc := par0_of_upgshape hq (e0_of_col col')
  have ap := anc0_par (anc_between f.target.path (a+l+1) (by omega) (by omega)) (by omega) pc
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ap.le
  have := par_lt _ _ _ _ hp
  have lp := (f.gap.toLayer.parent_iff hs (by omega : l < u)).mpr hp
  have lq := (f.gap.toLayer.parent_iff hs old).mpr hq
  have eq := T0H10Core.par1_row_eq_succ X.r1s lp
  have eq' := T0H10Core.par1_row_eq_succ X.r1s lq
  have pos := (upg_e12 jump).2
  have := X.z2 (a+l)
  have bot : entry M 2 (a+l) = entry M 2 (x+l) := f.gap.bot _ (by omega)
  have dep := f.gap.depth _ old
  have := f.gap.depth _ (by omega : t < u)
  have e : entry M 2 (a+(l+1)) = entry M 2 (x+(l+1)) := f.gap.bot _ old
  have e' : entry M 2 (a+t) = entry M 2 (x+t) := f.gap.bot _ (by omega)
  simp only [← Nat.add_assoc] at lq eq' dep e
  constructor
  · unfold upg
    rw [if_neg (by omega),lp]
    refine if_pos ⟨lq,?_⟩
    rw [col_eq_entries] at col' ⊢
    simp only [Prod.mk.injEq] at col' ⊢
    omega
  have pc' := par0_of_upgshape lq (by have := X.r0p _ _ pc;omega)
  intro j hj bad
  rw [par_take _ _ _ (by omega),pc'] at hj
  cases hj
  rw [col_take _ (by omega),bump_take _ (by omega)] at bad
  have := bump_e1 bad
  omega

theorem PastNode.bump_step (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (ne : m ≠ l) (top : entry M 2 (x+l) = 1) :
    ∃ q, PastNode M x u m q ∧ PastChange M rk x b a u q n true ∧
      rk true (a+q) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have pl : entry M 1 (x+l) ≠ 0 := by
    intro zero
    have := (sInvXJ_std H.std.1 H.std.2).1.r12 _ zero
    omega
  have pr : entry M 1 (a+l) ≠ 0 := by have := f.gap.mid _ pt.old;omega
  have bot : entry M 2 (a+l) = 1 := (f.gap.bot _ pt.old).trans top
  obtain ⟨t,hp,peer,base⟩ := PastNode.parent H.std hv f bound pt ne pl top
  have lt := par_lt _ _ _ _ hp
  have lp := par_lt _ _ _ _ peer
  have hl : x+l < (M.take b).length := by rw [List.length_take];omega
  have al : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have size : a+l < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have gl := (hv _ f.size).1.1
  have gr := (hv _ f.gap.room).1.1
  have sm := growth.small
  have call := (h.rank _ size).2.2 pr
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ (lt.trans hl)
  have oa := h.sub _ (lp.trans size) ((call.1 _ peer).trans sm)
  have prev : par (M.take (a+u)) 1 (a+l) = some (a+t) := by rw [par_take M 1 _ (by omega),peer]
  have root := read_prefix H.std hv (by omega : a+l < a+u) lp f.gap.room.le (.inl prev)
  have left : Pieces (RowsAt (M.take b) (x+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+l)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have old : Pieces (RowsAt (M.take (a+u)) (a+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sr.1 sr.2) gr (mem_children hm).2)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];exact pl)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+t)) ol left
  have rsub := subscript h.cons size pr (by omega) peer oa right
  have osub := subscript (consistent sr.1 sr.2) al (by rw [entry_take M 1 (by omega)];exact pr)
    (by rw [entry_take M 2 (by omega)];omega) prev (by rwa [root]) old
  have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
  have le : (valuation (M.take b)).v (x+l) ≤ (valuation M).v (a+l) := growth.le
  rw [lsub,base,rsub] at le
  rw [osub,root,rsub] at gain
  have gains : weight (RowsAt (M.take (a+u)) (a+l)) < weight (RowsAt M (a+l)) :=
    lt_of_not_ge (fun bad => gain.not_ge (add_le_add_left _ bad))
  have order : weight (RowsAt (M.take b) (x+l)) ≤ weight (RowsAt M (a+l)) :=
    le_of_not_gt (fun bad => le.not_gt (add_lt_add_left _ bad))
  obtain ⟨er,eo⟩ := PastNode.blocks_right H.std f pt top
  rw [PastNode.blocks_left H.std f pt] at left order
  rw [er] at right order gains
  rw [eo] at gains
  have lower (j) (under : Under (M.take (x+u)) (x+l) j) (k) (ch : k ∈ children (M.take (x+u)) j) :
      (valuation (M.take (a+u))).o (k+(a-x)) ≤ (valuation (M.take b)).o k := by
    have := (mem_children under.1).1
    have := (mem_children ch).1
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
    have child := pt.grand H.std under ch
    exact (bound _ child.path (by have := child.old;omega) child.nb).1.upper
  obtain ⟨j,under,k,ch,inc,sub⟩ := past_weight_witness left right gains order lower
    (fun _ under _ ch => PastNode.last_grand H hv h hh f bound pt sm pr (by omega) top under ch)
  have := (mem_children under.1).1
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have rank := PastNode.grand_rank h f pt pr (by omega) under ch
  simp only [offsetVal,show x+q+(a-x) = a+q by omega] at rank inc sub
  exact ⟨q,pt.grand H.std under ch,⟨rank.trans sm,inc,sub⟩,rank⟩

theorem PastNode.strict_bump (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (sm : rk false (a+l) < rk true n) (lt : PastStrict M x b a l false)
    (ne : m ≠ l) (top : entry M 2 (x+l) = 1) :
    ∃ q, PastNode M x u m q ∧ l ≤ q ∧ PastStrict M x b a q true ∧
      rk true (a+q) < rk false (a+l) := by
  have growth := PastNode.growth f bound pt sm lt
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have pl : entry M 1 (x+l) ≠ 0 := by
    intro zero
    have := (sInvXJ_std H.std.1 H.std.2).1.r12 _ zero
    omega
  have pr : entry M 1 (a+l) ≠ 0 := by have := f.gap.mid _ pt.old;omega
  have bot : entry M 2 (a+l) = 1 := (f.gap.bot _ pt.old).trans top
  obtain ⟨t,hp,peer,base⟩ := PastNode.parent H.std hv f bound pt ne pl top
  have earlier := par_lt _ _ _ _ hp
  have lp := par_lt _ _ _ _ peer
  have hl : x+l < (M.take b).length := by rw [List.length_take];omega
  have size : a+l < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have gl := (hv _ f.size).1.1
  have call := (h.rank _ size).2.2 pr
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ (earlier.trans hl)
  have oa := h.sub _ (lp.trans size) ((call.1 _ peer).trans sm)
  have left : Pieces (RowsAt (M.take b) (x+l)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+l)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];exact pl)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+t)) ol left
  have rsub := subscript h.cons size pr (by omega) peer oa right
  have sub : (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) := lt
  rw [lsub,base,rsub] at sub
  have gain : weight (RowsAt (M.take b) (x+l)) < weight (RowsAt M (a+l)) :=
    lt_of_not_ge (fun bad => sub.not_ge (add_le_add_left _ bad))
  rw [PastNode.blocks_left H.std f pt] at left gain
  rw [(PastNode.blocks_right H.std f pt top).1] at right gain
  by_contra bad
  apply gain.not_ge
  apply blocks_mono right left
  intro j under k ch
  have := (mem_children under.1).1
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have rank := PastNode.grand_rank h f pt pr (by omega) under ch
  simp only [offsetVal,show x+q+(a-x) = a+q by omega] at rank ⊢
  exact le_of_not_gt (fun gt => bad ⟨q,pt.grand H.std under ch,by omega,gt,rank⟩)

theorem PastNode.forward (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (bot : entry M 2 (x+l) = 0)
    (old : l+1 < u) :
    upg M (a+l) = some (a+l+1) ∧ upg M (x+l) = some (x+l+1) ∧
      TNB (M.take (x+u)) (x+l+1) ∧ PastChange M rk x b a u (l+1) n false ∧
      rk false (a+l+1) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have al := f.gap.room
  have pos := (PastNode.positive H.std f pt growth)
  have zero : entry M 2 (a+l) = 0 := (f.gap.bot _ pt.old).trans bot
  have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
  have le : (valuation (M.take b)).v (x+l) ≤ (valuation M).v (a+l) := growth.le
  have len : a+l < M.length := by omega
  have forward : upg M (a+l) = some (a+l+1) := by
    cases jump : upg M (a+l) with
    | none => exact (gain.ne (plain H.std hv al.le (by omega) zero jump).symm).elim
    | some k =>
      have seen := (upg_take M (by omega : a+l+1 < a+u)).trans jump
      obtain ⟨_,_,_,_,eq|⟨_,lt⟩⟩ := upg_spec jump
      · exact congrArg some (by omega)
      rw [left_jump H.std hv al (by omega) jump,upgraded h len growth.small pos zero jump] at gain
      exact (gain.ne (read_prefix H.std hv (by omega : a+l < a+u) lt al.le (.inr seen))).elim
  obtain ⟨left,nb⟩ := f.pull_forward H.std old forward
  have small := ((h.rank _ len).2.2 pos).2.1 zero _ forward
  rw [upgraded h len growth.small pos zero forward,left_jump H.std hv al (by omega) forward] at gain
  rw [upgraded h len growth.small pos zero forward,left_jump H.std hv f.size (by omega) left] at le
  exact ⟨forward,left,nb,⟨small.trans growth.small,gain,le⟩,small⟩

theorem PastNode.outside (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (bot : entry M 2 (x+l) = 0)
    (small : rk false (a+l) < rk true a) (old : l+1 < u) (off : ¬ Anc0 M (x+m) (x+l+1)) :
    ExitPoint M x (x+m) (x+l) ∧ upg M (x+l) = some (x+l+1) ∧
      IndexSlot M rk x b a u (l+1) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have al := f.gap.room
  obtain ⟨forward,left,_,next,rank⟩ := PastNode.forward H hv h f pt growth bot old
  have child := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega))
    (by omega) off
  have peer := (f.gap.toLayer.child_iff H.std old).mp child
  have exit {i} (jump : upg M (i+l) = some (i+l+1)) (ch : i+l+1 ∈ children M i) :
      par M 1 (i+l) = some i := by
    obtain ⟨p,hp,hq,eq,_⟩ := upg_spec jump
    have pc := par0_of_upgshape hq (e0_of_col eq)
    rw [(mem_children_iff.mp ch).2] at pc
    cases pc
    exact hp
  have hp := exit forward peer
  have pair := (bound _ pt.path (by omega) pt.nb).2
  rw [show x+l+(a-x)=a+l by omega] at pair
  have low := pair.upper
  have sa := Sibling.take (i:=a+u) H.std
  have par' : par (M.take (a+u)) 1 (a+l) = some a := by rw [par_take M 1 _ (by omega),hp]
  have pos := guard_high sa (hv _ al).1.1 (le1_par1_up
    (le1_self (by rw [List.length_take];omega)) par' (by rw [List.length_take];omega))
    (par_lt _ _ _ _ par')
  have root := read_prefix H.std hv (by omega : a+l < a+u) (par_lt _ _ _ _ hp) al.le (.inl par')
  rw [root] at pos
  rw [left_jump H.std hv al (by omega) forward] at pos low
  rw [left_jump H.std hv f.size (by omega) left] at low
  exact ⟨⟨f.left,pt.path,exit left child,bot⟩,left,
    ⟨child,peer,old,rank.trans small,pos.trans_le low,low,next.le,next.gain⟩⟩

theorem PastNode.seek (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (hr : rk true a < rk true n) (start : z' ≤ l)
    (closed : ∀ q, z' ≤ q → q < u → Anc0 M (x+m) (x+q) → ¬ Anc0 M (x+q) (x+u))
    {mode : Bool} (diff : PastStrict M x b a l mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastNode M x u m q ∧ entry M 2 (x+q) = 0 ∧ PastStrict M x b a q false ∧
      rk false (a+q) < rk true a ∧ (u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) := by
  have := f.gap.room
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    have growth := PastNode.growth f bound pt (small.trans hr) diff
    cases mode with
    | true =>
      obtain ⟨q,b,next,le,change,lt⟩ := PastNode.strict_output H hv h hh f bound pt (small.trans hr) diff
      exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have eq := BranchBounds.equal_index H.std hv f bound pt.path pt.old pt.nb f.seen
          exact (show (valuation (M.take b)).v (x+m) < (valuation M).v (a+m) from diff).ne eq
        obtain ⟨q,next,le,change,lt⟩ := PastNode.strict_bump H hv h f bound pt (small.trans hr) diff ne (by omega)
        exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨jump,left,nb,_,lt⟩ := PastNode.forward H hv h f pt growth bot old
          have next : PastNode M x u m (l+1) := ⟨sub,old,closed _ (by omega) old sub,nb⟩
          have pos := (PastNode.positive H.std f pt growth)
          have zero : entry M 2 (a+l) = 0 := (f.gap.bot _ pt.old).trans bot
          change (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) at diff
          rw [left_jump H.std hv f.size (by omega) left,
            upgraded h (by omega) growth.small pos zero jump] at diff
          exact ih _ (lt.trans_eq num) next (by omega) (mode:=false) diff (lt.trans small) rfl
        exact ⟨l,pt,bot,diff,small,.inr sub⟩
      exact ⟨l,pt,bot,diff,small,.inl end'.symm⟩

end Layered


namespace Layered

theorem PastNode.stop (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (off : ¬ Anc0 M (x+m) (x+u))
    {mode : Bool} (growth : PastChange M rk x b a u l n mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastNode M x u m q ∧ entry M 2 (x+q) = 0 ∧ PastChange M rk x b a u q n false ∧
      rk false (a+q) < rk true a ∧ (u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) := by
  have := f.gap.room
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    cases mode with
    | true =>
      obtain ⟨q,b,next,change,lt⟩ := PastNode.output_step H hv h hh f bound pt growth
      exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have nonempty : CL (M.take (a+u)) (a+m) ≠ [] := by
            have := f.before
            have pair := f.link.cl _ (by omega : x < x+m) (by rw [List.length_take];omega)
            rw [show x+m+(a-x)=a+m by omega] at pair
            simp [pair,f.seen]
          have gain : (valuation (M.take (a+u))).v (a+m) < (valuation M).v (a+m) := growth.gain
          exact gain.ne (index_fixed H.std hv f.gap.room.le nonempty).symm
        obtain ⟨q,next,change,lt⟩ := PastNode.bump_step H hv h hh f bound pt growth ne (by omega)
        exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨_,_,nb,change,lt⟩ := PastNode.forward H hv h f pt growth bot old
          have next : PastNode M x u m (l+1) := ⟨sub,old,fun path => off (sub.trans path),nb⟩
          exact ih _ (lt.trans_eq num) next change (lt.trans small) rfl
        exact ⟨l,pt,bot,growth,small,.inr sub⟩
      exact ⟨l,pt,bot,growth,small,.inl end'.symm⟩

theorem PastNode.rank (hs : standard M) (hv : Prior M) (hr : Rk M rk)
    (pt : PastNode M x u m l) (same : Layer M x i u)
    (seen : i+m ∈ CL M i) (bot : entry M 2 (x+l) = 0) :
    rk true (i+l) < rk true i := by
  have := pt.old
  have := pt.path.le
  have := same.size
  exact bottom_rank hs hv hr seen ((same.anc pt.old (by omega : m ≤ l)).mp pt.path)
    (by omega) ((same.bot l pt.old).trans bot)

theorem StableFrame.end_low (hs : standard M) (f : StableFrame M x b a r (l+1) m)
    (zero : entry M 2 a = 0) (left : x+l+1 ∈ children M x)
    (jump : upg M (a+l) = some j) : LowerLink M x (x+l) := by
  have := f.len
  have := f.size
  have := f.gap.room
  have := f.inside
  have := (mem_children f.left).1
  have old : l < l+1 := by omega
  have path : Anc0 M a (a+l) := by simpa [← Nat.add_assoc] using f.target.path
  obtain ⟨i,hp,hq,col',cases⟩ := upg_spec jump
  have pa : Anc0 M i a := by
    rcases anc0_total (anc0_of_par _ _ _ _ hp) path with h|h
    · exact h
    by_cases eq : i = a
    · subst i; exact .refl _
    have := anc0_e0_lt h (Ne.symm eq)
    have := e0_of_col col'
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have drop := f.gap.last
    simp only [← Nat.add_assoc] at drop
    rcases cases with rfl|⟨_,lt⟩
    · omega
    have := upg_climb_e0 jump (by omega)
    omega
  have lt : i < a := pa.le.lt_of_ne (by
    rintro rfl
    rw [f.gap.end_quiet hs left hp zero] at jump
    contradiction)
  apply (f.gap.toLayer.lower old (Nat.zero_le l)).mpr
  apply (lower_iff path (by omega)).mpr
  intro j aj jl gd
  obtain ⟨k,hk,sub⟩ := le1_par1_down gd (by omega)
  rw [hp] at hk
  cases hk
  have := (row_one sub).le
  omega

end Layered

#print axioms Layered.PastNode.stop
#print axioms Layered.StableFrame.end_low
#print axioms Layered.PastNode.seek
#print axioms Layered.PastNode.outside
#print axioms Layered.PastNode.bump_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
