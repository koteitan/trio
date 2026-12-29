import Inverse.VaultReturnPathGuard

/-! # Bounds for matched grandchildren of a changing subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Layer.forward_triple (hs : standard M) (g : Layer M x i t) (l : m+2 < t)
    (ch : x+m ∈ children M x) (hi : entry M 1 x < entry M 1 (x+m))
    (f : Triple M (x+m)) : Triple M (i+m) := by
  have := g.size
  have X := (sInvXJ_std hs.1 hs.2).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 hi
  have := (mem_children ch).1
  have := f.size
  have shift (s) (le : s ≤ m+2) (pr : par M 1 (x+s) = some x) :
      entry M 1 (i+s) + entry M 1 x = entry M 1 (x+s) + entry M 1 i := by
    exact g.along 0 s (by omega) (le1_par1_up (le1_self (by omega)) pr (by omega))
  have e := shift m (by omega) hp
  have e' := shift (m+1) (by omega) (t_bump_par1 f.bumpChild f.shape hp)
  have e'' := shift (m+2) le_rfl (f.parent ch hi)
  have d := g.depth _ (by omega : m < t)
  have d' := g.depth _ (by omega : m+1 < t)
  have d'' := g.depth _ l
  have bot := g.bot (m+1) (by omega)
  change entry M 2 (i+m+1) = entry M 2 (x+m+1) at bot
  have := X.r0p _ _ (mem_children_iff.mp f.bumpChild).2
  have := X.r0p _ _ (mem_children_iff.mp f.grand).2
  have one : entry M 2 (x+m+1) = 1 := e2_of_col f.shape
  have := bump_e1 f.shape
  have := f.mid
  simp only [← Nat.add_assoc] at e' e'' d' d''
  constructor
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  · rw [col_eq_entries,bump];simp only [Prod.mk.injEq];omega
  · exact mem_children_iff.mpr ⟨by omega,par0_next (by
      change entry M 0 (i+m+1) < entry M 0 (i+m+2);omega)⟩
  · omega



theorem IndexSlot.layer_weights (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n)
    (br : HighBranch M x (x+u-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (al : a+u < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m) :
    Pieces (RowsAt (M.take b) (x+m)) ∧ Pieces (RowsAt M (a+m)) ∧
    weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (a+m)) ∧
    weight (RowsAt (M.take (a+u)) (a+m)) < weight (RowsAt M (a+m)) := by
  have := f.inside
  have ch := f.right
  have cl := f.left
  have := (mem_children ch).1
  have := (mem_children cl).1
  obtain ⟨mid,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have par : par (M.take (a+u)) 1 (a+m) = some a := by rw [par_take _ _ _ (by omega),hp]
  have root := read_prefix hs hv (by omega : a+m < a+u) (mem_children ch).1 al.le (.inl par)
  have st := Sibling.take (i:=b) hs
  have old := Sibling.take (i:=a+u) hs
  have lv := (hv _ bl).1.1
  have av := (hv _ al).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have ha : a+m < (M.take (a+u)).length := by rw [List.length_take];omega
  have ot := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have prior : Pieces (RowsAt (M.take (a+u)) (a+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent old.1 old.2) av (mem_children hm).2)
  have rk' := ((h.rank _ (mem_children ch).2).2.2 (by omega)).2.2 (by omega)
  have right : Pieces (RowsAt M (a+m)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((rk' c hc hb k hm).trans (f.small.trans hr)),o_psi_form h.cons (mem_children hm).2⟩)
  have l := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp cl).2 (by omega))
    (lv.ot_v _ ((mem_children cl).1.trans hl)) left
  have r := subscript h.cons (mem_children ch).2 (by omega) (by omega) hp ot right
  have o := subscript (consistent old.1 old.2) ha (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) par (by rwa [root]) prior
  rw [root] at o
  have fix : add ((valuation M).v a) (weight (RowsAt (M.take b) (x+m))) =
      (valuation (M.take b)).v (x+m) :=
    (ab _ (isOT_sumN _ (fun e he => (left.terms e he).1)) (f.above.trans_eq l)).trans l.symm
  refine ⟨left,right,le_of_not_gt (fun lt => ?_),lt_of_not_ge (fun le => ?_)⟩
  · exact (fix.trans_le (f.upper.trans_eq r)).not_gt (add_lt_add_left _ lt)
  exact (o.symm.trans_lt (f.inc.trans_eq r)).not_ge (add_le_add_left _ le)



open BumpAt
structure BumpFrame (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a u m : Nat) : Prop
    extends LowIndex M rk x b a u m where
  gap : LayerGap M x a u
  before : x < a
  len : x+u < b
  size : b < M.length
  source : HighBranch M x (x+u-1)
  target : HighBranch M a (a+u-1)
  last : ∀ d ∈ CL (M.take (a+u)) a, d ≤ a+m
  control : LowBound M x b a u
  floor : ∀ l, 0 < l → l < u → LowerLink M x (x+l) → entry M 2 (x+l) = 0 →
    (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  rank : Broad.BumpAt M p n rk (a+m)
  link : Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  base : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a)

namespace BumpFrame
variable (f : BumpFrame M p n rk x b a u m)
include f

theorem common (hs : standard M) (hv : Prior M) :
    bumps (M.take (x+u)) (x+m) = children (M.take (x+u)) (x+m) ∧
    bumps (M.take (a+u)) (a+m) = (children (M.take (x+u)) (x+m)).map (· + (a-x)) := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.before
  have := (mem_children f.left).1
  have al := f.gap.room
  have hl : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have e := f.link.cl _ (by omega) hl
  have k := f.link.kids _ (by omega) hl
  rw [show x+m+(a-x) = a+m by omega] at e k
  have right : CL (M.take (a+u)) (a+m) = [] := by
    by_contra ne
    exact f.inc.ne (index_fixed hs hv al.le ne).symm
  have left : CL (M.take (x+u)) (x+m) = [] := by simpa [e] using right
  have lz := (f.source.high _ f.left (by omega)).2
  have rz := f.rank.bottom
  have lt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),lz]) left
  have rt := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),rz]) right
  constructor
  · exact List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h lt))
  exact (List.filter_eq_self.mpr (fun _ h => decide_eq_true (bump_of_topped (Sibling.take hs) h rt))).trans k

theorem under (hs : standard M) (hv : Prior M) (hc : c ∈ children (M.take (x+u)) (x+m)) :
    Under M (x+m) c ∧ Under M (a+m) (c+(a-x)) := by
  have := f.inside
  have := f.before
  obtain ⟨l,r⟩ := f.common hs hv
  have left := mem_bumps.mp (show c ∈ bumps (M.take (x+u)) (x+m) by rwa [l])
  have right := mem_bumps.mp (show c+(a-x) ∈ bumps (M.take (a+u)) (a+m) by rw [r];exact List.mem_map_of_mem hc)
  obtain ⟨_,hl⟩ := left
  obtain ⟨hm,hr⟩ := right
  rw [children_take,List.mem_filter] at hc hm
  have := of_decide_eq_true hc.2
  rw [col_take _ (by omega),bump_take _ (by omega)] at hl hr
  exact ⟨⟨hc.1,hl⟩,⟨hm.1,hr⟩⟩

theorem row (hc : c ∈ children (M.take (x+u)) (x+m)) :
    children (M.take (a+u)) (c+(a-x)) = (children (M.take (x+u)) c).map (· + (a-x)) :=
  f.link.kids _ (by have := (mem_children hc).1;omega) (mem_children hc).2



theorem pull (hl : x ≤ c) (hc : c < x+u) (path : Anc0 M (c+(a-x)) (a+u)) :
    Anc0 M c (x+u) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [show x+l+(a-x) = a+l by have := f.before;omega] at path
  exact f.gap.pull (by omega) path

theorem controls (hs : standard M) (hv : Prior M) : Controls M x b a u m := by
  intro c hc j hj
  obtain ⟨left,right⟩ := f.under hs hv hc
  have := (mem_children hc).1
  have := (mem_children hj).1
  have := f.before
  have jl := (mem_children hj).2
  rw [List.length_take] at jl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ j)
  have eq : x+l+(a-x) = a+l := by omega
  rw [eq]
  have child : a+l ∈ children (M.take (a+u)) (c+(a-x)) := by
    rw [f.row hc,← eq];exact List.mem_map_of_mem hj
  rw [children_take,List.mem_filter] at child hj
  have z := grand_zero hs left.1 left.2 hj.1
  have lo : entry M 1 (a+l) < entry M 1 (a+m) :=
    lt_of_not_ge fun ge => f.low ⟨_,_,right.1,right.2,child.1,ge⟩
  have := (f.target.high _ f.right (by omega)).1
  have := bump_e1 right.2
  have rightLink : LowerLink M a (a+l) := .previous f.right
    (.previous right.1 (.single child.1 (by omega)) lo.le) (by omega)
  have link := (f.gap.toLayer.lower (by omega : l < u) (Nat.zero_le l)).mpr rightLink
  by_cases suf : Anc0 M (a+l) (a+u-1)
  · obtain ⟨le,lt⟩ := f.control _ (by omega) (by omega) link z suf
    exact ⟨le,fun rev act => rev.not_gt (lt act)⟩
  have ge : (valuation M).o (a+l) ≤ (valuation (M.take (a+u))).o (a+l) := by
    by_contra! inc
    exact suf (grand_path hs hv f.gap.room f.target f.right right child.1 (by omega)
      rightLink.low inc f.last)
  refine ⟨ge.trans (f.floor _ (by omega) (by omega) link z),?_⟩
  intro _ path
  apply suf
  rw [show a+u-1=a+(u-1) by omega]
  exact (f.gap.anc (by omega : u-1 < u) (by omega : l ≤ u-1)).mp
    (anc_between path _ (by omega) (by omega))

end BumpFrame



theorem LowIndex.layer_depth (hs : standard M) (gap : LayerGap M x a u)
    (br : HighBranch M x (x+u-1)) (len : x+u < b) (bl : b < M.length)
    (f : LowIndex M rk x b a u m) (new : New M (a+m) (a+u)) :
    Anc0 M (x+m) (x+u) ∧ entry M 0 (x+m)+1 < entry M 0 (x+u) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := f.inside
  obtain ⟨j,hj,eq,path⟩ := new_path hs new (by omega) gap.room
  have left := gap.pull f.inside ((anc0_of_child hj).trans path)
  refine ⟨left,?_⟩
  obtain ⟨mid,top⟩ := br.high _ f.left (by omega)
  have := gap.depth _ f.inside
  have := e0_of_col eq
  have := gap.last
  by_cases ne : j ≠ a+u
  · have := anc0_e0_lt path ne;omega
  obtain rfl := not_ne_iff.mp ne
  have := bump_e1 eq
  have one : entry M 2 (a+u) = 1 := e2_of_col eq
  by_contra! le
  obtain ⟨c,hc,ha⟩ := child_toward left (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  obtain rfl : c = x+u := by
    by_contra hn
    have := anc0_e0_lt ha hn
    omega
  have := X.loc.2.1 _ _ top hc
  have := X.z2 (x+u)
  have := gap.drop (by omega) m f.inside left
  omega


namespace BumpFrame
variable (f : BumpFrame M p n rk x b a u m)
include f

theorem active (hs : standard M) (new : New M (a+m) (a+u)) :
    ∃ c ∈ children (M.take (x+u)) (x+m), Anc0 M c (x+u) := by
  obtain ⟨path,deep⟩ := f.toLowIndex.layer_depth hs f.gap f.source f.len f.size new
  have := f.len
  have := f.size
  have := f.inside
  obtain ⟨c,hc,ha⟩ := child_toward path (by omega) (by omega)
  have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp hc).2
  have lt := ha.le.lt_of_ne (by intro e;subst c;omega)
  exact ⟨c,by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true lt⟩,ha⟩


def BumpGuard (M : Mat) (x b a u m : Nat) :=
  ∀ c ∈ children (M.take (x+u)) (x+m), x+u ∈ children M c → PathGuard M x b a u

set_option maxHeartbeats 850000 in
theorem tail (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (guarded : BumpGuard M x b a u m)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (leaf : x+u ∈ children M c)
    (hk : k ∈ children M (c+(a-x))) (late : a+u ≤ k) :
    (valuation M).o k < (valuation (M.take b)).o (x+u) := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := f.before
  have := f.len
  have := f.inside
  have hl := f.gap.room
  have cl := (mem_children hc).2
  have cm := (mem_children hc).1
  rw [List.length_take] at cl
  obtain ⟨lb,rb⟩ := f.under H.std hv hc
  have hr := anc_between (anc0_of_child hk) (a+u) (by omega) late
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := e0_of_col rb.2
  have := e0_of_col lb.2
  have := f.gap.depth _ f.inside
  have := f.gap.last
  obtain ⟨j,hj,ha⟩ := child_toward hr (by omega) hl
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  obtain rfl : j = a+u := by
    by_contra hn
    have := anc0_e0_lt ha hn
    omega
  have bot := grand_zero H.std lb.1 lb.2 leaf
  have zero : entry M 2 c = 1 := e2_of_col lb.2
  have top := (f.source.high _ f.left (by omega)).2
  have parent (e) (hp : par M 1 (x+u) = some e) : TRIO.le1 M e x := by
    have gd := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
      (mem_children leaf).2
    exact guard_below f.left (guard_below lb.1 (guard_below leaf gd (par_lt _ _ _ _ hp).ne)
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp zero))
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp top)
  obtain ⟨q',guard,mid,ev⟩ := guarded c hc leaf bot parent (by omega)
  have := child_mid H.std hj hk late
  have := (f.target.high _ f.right (by omega)).1
  have := bump_e1 rb.2
  have low : entry M 1 k < entry M 1 (a+m) := lt_of_not_ge fun le => f.low ⟨_,_,rb.1,rb.2,hk,le⟩
  have v := f.rank
  have gr := le1_par1_up guard (par1_of_child (mem_children_iff.mp f.right).2 (by omega))
    (mem_children f.right).2
  have kl := (mem_children hk).2
  have rank := (h.rank _ kl).1.trans (v.rank h rb hk)
  have bound : (valuation M).v k ≤ (valuation M).v q' := by
    apply ceiling H h hh v.prior ((guard_rank h.rank gr).trans_lt v.small)
      ((middle_ancestor gr).trans (anc0_of_child rb.1)) rb.2 hk rank v.small low (by omega)
    intro w path ne le
    have sub := anc0_par (anc0_par path ne (mem_children_iff.mp hk).2)
      (by intro e;subst w;omega) (mem_children_iff.mp rb.1).2
    exact earlier_of_guard gr sub (by omega)
  have st := Sibling.take (i:=b) H.std
  have := f.size
  rw [(output h hh kl ((v.rank h rb hk).trans v.small)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
      x+u < (M.take b).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (bound.trans_lt ev))

end BumpFrame


namespace BumpFrame
variable (f : BumpFrame M p n rk x b a u m)
include f

theorem row_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (guarded : BumpGuard M x b a u m)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (cmp' : ∀ k ∈ children (M.take (x+u)) c,
      (valuation M).o (k+(a-x)) ≤ (valuation (M.take b)).o k ∧
      ((valuation (M.take b)).o k ≤ (valuation M).o (k+(a-x)) → ¬ Anc0 M k (x+u))) :
    let F := term (M.take b) c
    let G := term M (c+(a-x))
    G ≤ F ∧ (F ≤ G → ¬ Anc0 M c (x+u) ∧
      ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k) := by
  have := f.len
  have := f.size
  have cl := (mem_children hc).2
  have cm := (mem_children hc).1
  rw [List.length_take] at cl
  let A := children (M.take (x+u)) c
  let F := (valuation (M.take b)).o
  let G := (valuation M).o ∘ (· + (a-x))
  obtain ⟨L,left,lateL⟩ := RowCut.kids (M.take b) c (x+u)
  rw [List.take_take,min_eq_left f.len.le] at left
  obtain ⟨R,right,late⟩ := RowCut.kids M (c+(a-x)) (a+u)
  rw [f.row hc] at right
  have l : rowAt (M.take b) c = A.map F ++ L.map F := by rw [rowAt,left,List.map_append]
  have r : rowAt M (c+(a-x)) = A.map G ++ R.map (valuation M).o := by
    rw [rowAt,right,List.map_append,List.map_map]
  have st := Sibling.take (i:=b) H.std
  have leftRow : ∀ e ∈ rowAt (M.take b) c, Single e := List.forall_mem_map.mpr
    (fun _ he => single_o (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children he).2)
  have rightRow := f.rank.row H hv h hh (f.under H.std hv hc).2
  have lo := isOT_sumN _ (fun _ he => (leftRow _ he).1)
  have ro := isOT_sumN _ (fun _ he => (rightRow.1 _ he).1)
  rw [l] at leftRow
  rw [r] at rightRow
  have old (k) (hk : k ∈ A) : k < x+u := by
    have := (mem_children hk).2
    rw [List.length_take] at this
    omega
  have cmp (k) (hk : k ∈ A) : G k ≤ F k :=
    (cmp' _ hk).1
  have rev (le : term (M.take b) c ≤ term M (c+(a-x))) :
      sumN (A.map F ++ L.map F) ≤ sumN (A.map G ++ R.map (valuation M).o) := by
    rw [← l,← r]
    exact le_of_not_gt fun lt => le.not_gt (omega_lt_omega ro lo lt)
  have still (le : term (M.take b) c ≤ term M (c+(a-x))) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ A,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k := by
    have agree := RowCut.agree leftRow rightRow cmp (rev le)
    refine ⟨?_,fun k hk => agree _ hk⟩
    intro path
    obtain ⟨k,hk,ha⟩ := child_toward path (by omega) (by omega)
    rcases ha.le.lt_or_eq with lt|e
    · have mem : k ∈ A := by
        unfold A;rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true lt⟩
      exact (cmp' _ mem).2 (agree k mem).ge ha
    subst k
    have mem : x+u ∈ children (M.take b) c := by
      rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true f.len⟩
    have last : ∃ S, L = (x+u)::S := by
      rw [left] at mem
      have hx := (List.mem_append.mp mem).resolve_left (fun he => (lt_irrefl _ (old _ he)))
      obtain ⟨D,S,e⟩ := List.append_of_mem hx
      have ord := children_sorted (M.take b) c
      rw [left,e] at ord
      have nil : D = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro z hz
        have lt := (List.pairwise_append.mp (List.pairwise_append.mp ord).2.1).2.2
          z hz _ List.mem_cons_self
        exact lt.not_ge (lateL _ (by rw [e];exact List.mem_append_left _ hz)))
      exact ⟨_,by rw [e,nil,List.nil_append]⟩
    obtain ⟨S,rfl⟩ := last
    rw [List.map_cons] at leftRow
    apply (rev le).not_gt
    apply RowCut.extra leftRow rightRow cmp
    intro e he
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp he
    exact f.tail H hv h hh guarded hc hk (by rw [right];exact List.mem_append_right _ hk') (late _ hk')
  refine ⟨le_of_not_gt (fun gt => ?_),still⟩
  have nil : R = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro k hk
    have mem : k ∈ children M (c+(a-x)) := by rw [right];exact List.mem_append_right _ hk
    exact (still gt.le).1 (f.pull (by omega) (by omega)
      (anc_between (anc0_of_child mem) _ (by have := f.before;omega) (late k hk))))
  apply gt.not_ge
  apply omega_le_omegaO ro lo
  rw [nil,List.map_nil,List.append_nil] at rightRow r
  rw [r,l]
  exact RowCut.extend leftRow rightRow cmp

theorem balance (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (guarded : BumpGuard M x b a u m)
    (hr : rk true a < rk true n) (sharp : Broad.Sharp M rk (rk false (a+m)))
    (cmp : Controls M x b a u m) :
    BumpBalance M x b a u m := by
  have := f.inside
  have := f.len
  have al := f.gap.room
  obtain ⟨pl,pr,le,inc⟩ := f.toIndexSlot.layer_weights H.std hv h hr f.source f.target f.len f.size al f.base
  obtain ⟨left,right⟩ := f.common H.std hv
  obtain ⟨L,el⟩ := bumps_extend (by omega : x+m < x+u) (M.take b)
  rw [List.take_take,min_eq_left f.len.le,left] at el
  obtain ⟨R,er⟩ := bumps_extend (by omega : a+m < a+u) M
  rw [right] at er
  have sl : ∀ t ∈ one :: (bumps (M.take b) (x+m)).map (term (M.take b)), Single t := by
    have ht := pl.terms
    rw [RowsAt,blocks,List.map_map] at ht
    exact ht
  have sr := f.rank.terms H hv h hh sharp
  have ot := isOT_sumN _ (fun _ he => (sl _ he).1)
  have ot' : ∀ t ∈ one :: (bumps M (a+m)).map (term M), Single t := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rfl,z,z,rfl⟩
    exact sr.1 _ ht
  have bound := isOT_sumN _ (fun _ ht => (ot' _ ht).1)
  have same (c) (hc : c ∈ children (M.take (x+u)) (x+m)) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take b)).o k := by
    apply (f.row_bound H hv h hh guarded hc (cmp _ hc)).2
    by_contra! lt
    apply le.not_gt
    rw [weight_formula,weight_formula]
    apply omega_lt_omega bound ot
    rw [el,List.map_append] at sl ⊢
    rw [er,List.map_append,List.map_map] at sr ⊢
    exact leading_one sl sr (fun _ he => (f.row_bound H hv h hh guarded he (cmp _ he)).1) ⟨_,hc,lt⟩
  have no : ¬ New M (a+m) (a+u) := by
    intro new
    obtain ⟨c,hc,path⟩ := f.active H.std new
    exact (same _ hc).1 path

  have full : RowsAt (M.take b) (x+m) = RowsAt M (a+m) ++ L.map
      (fun c => (children (M.take b) c).map (valuation (M.take b)).o) := by
    unfold RowsAt
    rw [unchanged no (by omega)]
    change (bumps (M.take b) (x+m)).map _ = (bumps (M.take (a+u)) (a+m)).map _ ++ _
    rw [el,right,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    have cl := (mem_children hc).2
    rw [List.length_take] at cl
    have eq : children (M.take b) c = children (M.take (x+u)) c := by
      rw [children_take,children_take]
      apply List.filter_congr
      intro k hk
      have : k < x+u := lt_of_not_ge fun ge => (same _ hc).1
        (anc_between (anc0_of_child hk) _ (by omega) ge)
      simp [this,this.trans f.len]
    simp only [Function.comp_apply,eq,f.row hc,List.map_map]
    exact List.map_congr_left (fun k hk => ((same _ hc).2 _ hk).symm)
  cases L with
  | nil => exact ⟨no,same,by simpa using el,by simpa using full⟩
  | cons c L =>
    apply (le.not_gt _).elim
    apply weight_strict pl pr
    exact ⟨_,_,_,[],full,(List.append_nil _).symm,by simp⟩

end BumpFrame


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem StrictWindow.short_branch (f : StrictWindow M x b y t) (pos : 1 < u) (le : u ≤ t) :
    HighBranch M x (x+u-1) := by
  exact ⟨anc_between f.active _ (by omega) (by omega),fun _ ch l => f.left.high _ ch (by omega)⟩

theorem LowIndex.frame (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (lower : Broad.BelowRank M rk (rk true y))
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (low : LowBound M x b a u)
    (le : m ≤ l) (f : LowIndex M rk x b a u l) :
    BumpFrame M p n rk x b a u l := by
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt small
  have ab := (path.absorbs H h hh prev small start.bot).2.2
  have := f.inside
  have := start.before
  have := v.before
  have := start.rightLen
  have := start.len
  have maps := (v.maps H.std hv h small start.toInnerStart len last v.long le_rfl).2
  have link := start.structural v.long len maps
  obtain ⟨mid,top⟩ := v.target.high _ f.right (by omega)
  have rank := f.small.trans_le path.rank
  have atB : Broad.BumpAt M p n rk (a+l) := ⟨by omega,top,f.small.trans hr,
    fun nn h' => prev nn (h'.trans rank),fun g' call q le' sm =>
      lower g' call q le' (sm.trans rank)⟩
  rw [← start.same] at ab link
  refine ⟨f,gap,by omega,by omega,start.size,start.short_branch v.long len,v.target,?_,low,?_,atB,link,ab⟩
  · obtain ⟨R,e⟩ := slot.right
    have ord := cl_sorted (M.take (a+u)) a
    rw [e] at ord ⊢
    intro j hj
    rcases List.mem_append.mp hj with mem|mem
    · have := (List.pairwise_append.mp ord).2.2 j mem (a+m) (by simp)
      omega
    rw [List.mem_singleton.mp mem]
    omega
  intro q pos old ll bot
  have yl := (start.layer.lower (old.trans_le len) (Nat.zero_le _)).mp ll
  obtain ⟨_,m'⟩ := maps.explicit
  have ng := unguarded (by omega : y < y+q) yl.low (.refl _)
  have eq := (m'.low (y+q) (by omega) (by rw [List.length_take];omega)
    (by rw [take_guard (by omega) (by omega)];exact ng)).1
  have nb : TNB M (x+q) := by
    intro j _ he
    have : entry M 2 (x+q) = 1 := e2_of_col he
    omega
  have up := (start.bound _ v.long len (x+q) (by omega) (by omega) nb).2.1
  rw [show y+q+(a-y)=a+q by omega] at eq
  rw [show x+q+(y-x)=y+q by omega] at up
  exact eq.trans_le up

#print axioms LowIndex.frame
#print axioms BumpFrame.balance
#print axioms BumpFrame.active
#print axioms BumpFrame.tail
#print axioms Layer.forward_triple
#print axioms BumpFrame.controls
#print axioms IndexSlot.layer_weights
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
