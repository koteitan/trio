import Inverse.VaultReturnGrandWeight

/-! # A direct difference beneath a changing index must reveal a bottom-zero term -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


open BumpAt
set_option maxHeartbeats 900000 in
theorem AllRaised.no_bump (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (ch : d+s+u ∈ children M (d+s+q)) :
    entry M 2 (d+s+u) = 0 ∧ (valuation M).v (a+q) = (valuation (M.take (d+t+1))).v (d+s+q) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := pt.old
  have := slot.pos
  have := cur.path.le
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨_,mid,bot⟩ := pt.peer H.std f cur
  obtain ⟨left,right,le,_⟩ := pt.weights H hv h f cur index
  have old : d+s+q < (M.take (d+s+u)).length := by rw [List.length_take];omega
  have eq' : RowsAt M (a+q) =
      blocks (M.take (d+s+u)) (offsetVal (valuation M) (a-(d+s))) (d+s+q) := by
    rw [RowsAt,unchanged (pt.no_new H.std f cur ch) (by omega)]
    have eq := f.link.blocks_eq (ρ:=valuation M) (Sibling.take H.std)
      (by omega : d+s < d+s+q) old (by rw [entry_take M 2 (by omega),top])
    rwa [show d+s+q+(a-(d+s))=a+q by omega] at eq
  rw [eq'] at right le
  have full : d+s+u ∈ children (M.take (d+t+1)) (d+s+q) := by
    rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true f.len⟩
  obtain ⟨R,er,nonnil⟩ := direct_blocks full (valuation (M.take (d+t+1)))
  rw [List.take_take,min_eq_left f.len.le] at er
  rw [RowsAt,er] at left le
  have prev : Pieces (blocks (M.take (d+s+u)) (valuation (M.take (d+t+1))) (d+s+q)) :=
    fun _ hm => left _ (List.mem_append_left _ hm)
  have order : weight (RowsAt M (a+q)) ≤ weight (blocks (M.take (d+s+u))
      (valuation (M.take (d+t+1))) (d+s+q)) := by
    rw [eq']
    apply blocks_mono right prev
    intro j' under k' child
    have := (mem_children under.1).1
    have := (mem_children child).1
    have lim := (mem_children child).2
    rw [List.length_take] at lim
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ k')
    have rank := pt.grand_rank h f (by omega) (by omega) under child
    have path := anc0_of_take ((anc0_of_child under.1).trans (anc0_of_child child))
    have node : PastNode M (d+s) u m e := by
      refine ⟨cur.path.trans ((anc0_of_child pt.child).trans path),by omega,
        direct_closed ch (by omega) (by omega),?_⟩
      intro i' _ eq
      have := grand_zero (Sibling.take H.std) under.1 under.2 child
      have := e2_of_col eq
      omega
    simp only [offsetVal,show d+s+e+(a-(d+s))=a+e by omega] at rank ⊢
    exact le_of_not_gt (fun gt => cur.bump_upper H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on
      pt index.empty ch node (by omega) (mode:=true) (rank.trans (index.small.trans cur.smaller)) gt)
  have nil : R = [] := by
    cases R with
    | nil => rfl
    | cons e R =>
      rw [eq'] at order
      exact ((weight_strict left prev ⟨_,e,R,[],rfl,(List.append_nil _).symm,by simp⟩).not_ge
        (le.trans order)).elim
  have zero := nonbump_zero H.std top ch (fun eq => nonnil
    (by rw [col_take M f.len,bump_take M (by omega),eq]) nil)
  rw [nil,List.append_nil] at er
  rw [← er] at order
  have hp := par1_of_child (mem_children_iff.mp pt.child).2
    (by have := (cur.all _ pt.child (by omega)).1;omega)
  have peer := par1_of_child (mem_children_iff.mp (pt.peer H.std f cur).1).2 (by omega)
  have st := Sibling.take (i:=d+t+1) H.std
  have hl : d+s+q < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have al : a+q < M.length := by omega
  rw [← eq'] at right
  rw [nil,List.append_nil,← er] at left
  have lhs := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];have := par1_entry_lt hp;omega)
    (by rw [entry_take M 2 (by omega),top];decide)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (d+s+z'))
    ((hv _ f.size).1.1.ot_v _ ((mem_children pt.child).1.trans hl)) left
  have rhs := subscript h.cons al (by omega) (by omega) peer
    (h.sub _ (by omega) ((((h.rank _ al).2.2 (by omega)).1 _ peer).trans index.gain.small)) right
  refine ⟨zero,le_antisymm ?_ index.gain.le⟩
  rw [lhs,rhs,cur.target.same]
  exact add_le_add_left _ order


theorem PastNode.seek_except (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (hr : rk true a < rk true n) (start : z' ≤ l)
    (closed : ∀ q, z' ≤ q → q < u → Anc0 M (x+m) (x+q) → Anc0 M (x+q) (x+u) →
      (valuation M).v (a+q) ≤ (valuation (M.take b)).v (x+q))
    {mode : Bool} (diff : PastStrict M x b a l mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastNode M x u m q ∧ entry M 2 (x+q) = 0 ∧ PastStrict M x b a q false ∧
      rk false (a+q) < rk true a ∧ (u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) := by
  have := f.gap.size
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    have growth := pt.growth f bound (small.trans hr) diff
    cases mode with
    | true =>
      obtain ⟨q,b,next,le,change,lt⟩ := pt.strict_output H hv h hh f bound (small.trans hr) diff
      exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have eq := bound.equal_index H.std hv f pt.path pt.old pt.nb f.seen
          exact (show (valuation (M.take b)).v (x+m) < (valuation M).v (a+m) from diff).ne eq
        obtain ⟨q,next,le,change,lt⟩ := pt.strict_bump H hv h f bound (small.trans hr) diff ne (by omega)
        exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨jump,left,nb,_,lt⟩ := pt.forward H hv h f growth bot old
          have pos := (pt.positive H.std f growth).2
          have zero : entry M 2 (a+l) = 0 := (e2_of_col (f.gap.same _ pt.old)).trans bot
          change (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) at diff
          rw [left_jump H.std hv f.size (by omega) left,
            upgraded h (by omega) growth.small pos zero jump] at diff
          have next : PastNode M x u m (l+1) :=
            ⟨sub,old,fun ha => diff.not_ge (closed _ (by omega) old sub ha),nb⟩
          exact ih _ (lt.trans_eq num) next (by omega) (mode:=false) diff (lt.trans small) rfl
        exact ⟨l,pt,bot,diff,small,.inr sub⟩
      exact ⟨l,pt,bot,diff,small,.inl end'.symm⟩


theorem AllRaised.previous_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (ch : d+s+u ∈ children M (d+s+q)) (past : PastNode M (d+s) u m w') (lt : z' < w')
    (sm : rk true (a+w') < rk true a) :
    (valuation M).o (a+w') ≤ (valuation (M.take (d+t+1))).o (d+s+w') := by
  by_contra! gt
  have f := cnt.frame
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have close (e) (lo : z' < e) (old : e < u)
      (_ : Anc0 M (d+s+m) (d+s+e)) (ha : Anc0 M (d+s+e) (d+s+u)) :
      (valuation M).v (a+e) ≤ (valuation (M.take (d+t+1))).v (d+s+e) := by
    have eq' : e = q := by
      have under := anc0_par ha (by omega) (mem_children_iff.mp ch).2
      by_contra ne
      have := (anc0_par under (by omega) (mem_children_iff.mp pt.child).2).le
      omega
    subst e
    exact (cur.no_bump H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index ch).2.le
  obtain ⟨e,node,zero,diff,rank,last'⟩ := past.seek_except H hv h hh f bound hr lt
    close (mode:=true) gt sm
  have := node.path.le
  have := node.old
  have end' := last'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  exact node.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on zero diff rank end'
    (fun _ _ jump hp => pt.direct_parent H.std gap cur index.empty ch end' zero jump hp)

#print axioms AllRaised.previous_upper
#print axioms AllRaised.no_bump
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
