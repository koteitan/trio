import Inverse.VaultReturnLayerTriplePrefix

/-! # The source index bounds a balanced row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

open Cut.BumpAt
variable {V U : T}
theorem IndexSlot.layer_equal (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n)
    (br : HighBranch M x (x+u-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (al : a+u < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m) (bal : BumpBalance M x b a u m) :
    (valuation (M.take b)).v (x+m) = (valuation M).v (a+m) := by

  have := f.inside
  have ch := f.right
  have cl := f.left
  have := (mem_children ch).1
  have := (mem_children cl).1
  obtain ⟨mid,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have st := Sibling.take (i:=b) hs
  have lv := (hv _ bl).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have ot := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have rk' := ((h.rank _ (mem_children ch).2).2.2 (by omega)).2.2 (by omega)
  have right : Pieces (RowsAt M (a+m)) :=
    pieces_iff.mpr (fun c hc hb k hm =>
      ⟨h.out _ (mem_children hm).2 ((rk' c hc hb k hm).trans (f.small.trans hr)),o_psi_form h.cons (mem_children hm).2⟩)
  have l := subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp cl).2 (by omega))
    (lv.ot_v _ ((mem_children cl).1.trans hl)) left
  have r := subscript h.cons (mem_children ch).2 (by omega) (by omega) hp ot right
  have fix : add ((valuation M).v a) (weight (RowsAt (M.take b) (x+m))) =
      (valuation (M.take b)).v (x+m) :=
    (ab _ (isOT_sumN _ (fun e he => (left.terms e he).1)) (f.above.trans_eq l)).trans l.symm

  rw [bal.rows] at fix
  exact fix.symm.trans r.symm


namespace BumpFrame
variable (f : BumpFrame M p n rk x b a u m)
    (before : x < i) (il : i+u < M.length)
    (map : Structural.BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
include f before il map

theorem source_bumps (hs : standard M) (hv : Prior M) :
    bumps (M.take (i+u)) (i+m) = (children (M.take (x+u)) (x+m)).map (· + (i-x)) := by
  have := f.len
  have := f.size
  have := f.inside
  have pos := (mem_children f.left).1
  have ml : x+m < (M.take (x+u)).length := by rw [List.length_take];omega
  have eq := map.kids _ pos ml
  rw [show i+m = x+m+(i-x) by omega]
  unfold bumps
  rw [eq,List.filter_eq_self]
  intro j hj
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
  have hb := mem_bumps.mp (show c ∈ bumps (M.take (x+u)) (x+m) by rw [(f.common hs hv).1];exact hc)
  exact decide_eq_true (map.bump _ pos ml _ hc hb.2)

theorem source_child (hs : standard M) (hv : Prior M)
    (hc : c ∈ children (M.take (x+u)) (x+m))
    (hk : k ∈ children (M.take (x+u)) c) :
    Under M (i+m) (c+(i-x)) ∧ k+(i-x) ∈ children M (c+(i-x)) := by
  have := f.inside
  have := (mem_children hc).1
  have cell := mem_bumps.mp (show c+(i-x) ∈ bumps (M.take (i+u)) (i+m) by
    rw [f.source_bumps before il map hs hv];exact List.mem_map_of_mem hc)
  have mem : k+(i-x) ∈ children (M.take (i+u)) (c+(i-x)) := by
    rw [map.kids _ (by omega) (mem_children hc).2];exact List.mem_map_of_mem hk
  obtain ⟨ch,sh⟩ := cell
  rw [children_take,List.mem_filter] at ch mem
  rw [col_take M (of_decide_eq_true ch.2),bump_take M (by omega)] at sh
  exact ⟨⟨ch.1,sh⟩,mem.1⟩

theorem source_weight (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (bal : BumpBalance M x b a u m)
    (pos : entry M 1 (i+m) ≠ 0) (bot : entry M 2 (i+m) ≠ 0)
    (sm : rk false (i+m) < rk true n)
    (le : ∀ c ∈ children (M.take (x+u)) (x+m), ∀ k ∈ children (M.take (x+u)) c,
      (valuation (M.take b)).o k ≤ (valuation M).o (k+(i-x))) :
    weight (RowsAt (M.take b) (x+m)) ≤ weight (RowsAt M (i+m)) := by
  have := f.inside
  have := f.len
  have := f.size
  have rank := ((h.rank _ (by omega : i+m < M.length)).2.2 pos).2.2 bot
  have hL := (hv _ f.size).1.1
  have st := Sibling.take (i:=b) H.std
  have pl : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hk => single_o (consistent st.1 st.2) hL (mem_children hk).2)
  have pr : Pieces (RowsAt M (i+m)) :=
    pieces_iff.mpr (fun c hc hb k hk =>
      ⟨h.out _ (mem_children hk).2 ((rank _ hc hb _ hk).trans sm),o_psi_form h.cons (mem_children hk).2⟩)
  have parts {N : Mat} {j : Nat} (p' : Pieces (RowsAt N j)) :
      ∀ c ∈ bumps N j, isOT (term N c) = true := fun c hc =>
    (p'.terms _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=power)
      (List.mem_map_of_mem (f:=fun c => (children N c).map (valuation N).o) hc)))).1
  unfold weight
  apply omega_le_omegaO (isOT_sumN _ (fun _ he => (pl.terms _ he).1))
    (isOT_sumN _ (fun _ he => (pr.terms _ he).1))
  change sumN ([one] ++ (RowsAt (M.take b) (x+m)).map power) ≤
    sumN ([one] ++ (RowsAt M (i+m)).map power)
  rw [RowsAt,RowsAt,blocks,blocks,List.map_map,List.map_map]
  apply shifted_sum_le (d:=i-x) _ (parts pl) (parts pr) _ (by simp [isOT_one])
  · obtain ⟨R,er⟩ := bumps_extend (by omega : i+m < i+u) M
    rw [f.source_bumps before il map H.std hv,← bal.all] at er
    exact ⟨R,er⟩
  intro c hc
  have hc' := hc
  rw [bal.all] at hc'
  have := (mem_children hc').1
  have cl := (mem_children hc').2
  have eq : children (M.take b) c = children (M.take (x+u)) c := by
    rw [children_take,children_take]
    apply List.filter_congr
    intro k hk
    have : k < x+u := lt_of_not_ge fun ge => (bal.closed _ hc').1
      (anc_between (anc0_of_child hk) _ (by rw [List.length_take] at cl;omega) ge)
    simp [this,this.trans f.len]
  have right : ∃ R, children M (c+(i-x)) = (children (M.take b) c).map (· + (i-x)) ++ R := by
    rw [eq,← map.kids _ (by omega) cl,children_take]
    exact ⟨_,AT0.filter_lt_split _ _ (children_sorted M _)⟩
  have under := mem_bumps.mp (show c+(i-x) ∈ bumps M (i+m) by
    obtain ⟨R,er⟩ := bumps_extend (by omega : i+m < i+u) M
    rw [er,f.source_bumps before il map H.std hv]
    exact List.mem_append_left _ (List.mem_map_of_mem hc'))
  have left := fun k (hk : k ∈ children (M.take b) c) => hL.ot_o _ (mem_children hk).2
  have rt := fun k (hk : k ∈ children M (c+(i-x))) =>
    h.out _ (mem_children hk).2 ((rank _ under.1 under.2 _ hk).trans sm)
  apply omega_le_omega (isOT_sumN _ (List.forall_mem_map.mpr left))
    (isOT_sumN _ (List.forall_mem_map.mpr rt))
  apply shifted_sum_le (P:=[]) right left rt _ (by simp)
  rw [eq];exact le _ hc'
end BumpFrame


theorem BumpFrame.lower_source (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : BumpFrame M p n rk x b a u m)
    (before : x < i) (il : i+u < M.length)
    (map : Structural.BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (bal : BumpBalance M x b a u m)
    (ch : i+m ∈ children M i) (high : HighBranch M i (i+u-1))
    (sm : rk false (i+m) < rk true n)
    (base : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (le : ∀ c ∈ children (M.take (x+u)) (x+m), ∀ k ∈ children (M.take (x+u)) c,
      (valuation (M.take b)).o k ≤ (valuation M).o (k+(i-x))) :
    (valuation (M.take b)).v (x+m) ≤ (valuation M).v (i+m) := by
  have := f.inside
  have := f.len
  have := f.size
  obtain ⟨hm,zr⟩ := high.high _ ch (by omega)
  obtain ⟨lh,zl⟩ := f.source.high _ f.left (by omega)
  have pos : entry M 1 (i+m) ≠ 0 := by omega
  have bot : entry M 2 (i+m) ≠ 0 := by omega
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have ri := (mem_children ch).2
  have st := Sibling.take (i:=b) H.std
  have lv := (hv _ f.size).1.1
  have hl : x+m < (M.take b).length := by rw [List.length_take];omega
  have left : Pieces (RowsAt (M.take b) (x+m)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent st.1 st.2) lv (mem_children hm).2)
  have rank := (h.rank _ ri).2.2 pos
  have ot := h.sub _ (by omega : i < M.length) ((rank.1 _ hp).trans sm)
  have right : Pieces (RowsAt M (i+m)) :=
    pieces_iff.mpr (fun c hc hb k hk =>
      ⟨h.out _ (mem_children hk).2 ((rank.2.2 bot _ hc hb _ hk).trans sm),o_psi_form h.cons (mem_children hk).2⟩)
  rw [subscript (consistent st.1 st.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) (i:=x)
    (by rw [par_take _ _ _ (by omega)];exact par1_of_child (mem_children_iff.mp f.left).2 (by omega))
    (lv.ot_v _ ((mem_children f.left).1.trans hl)) left,
    subscript h.cons ri pos bot hp ot right]
  exact (add_le_add_right _ ot left.ot base).trans
    (add_le_add_left _ (f.source_weight before il map H hv h bal pos bot sm le))

set_option maxHeartbeats 850000 in


theorem BumpFrame.source_le (H : Data M p) (hv : Prior M) (h : Ready M (valuation M) rk n)
    (f : BumpFrame M p n rk x b a u m)
    (before : x < i) (il : i+u < M.length)
    (map : Structural.BranchMap (M.take (x+u)) (M.take (i+u)) x (i-x) V U)
    (bal : BumpBalance M x b a u m)
    (ch : i+m ∈ children M i) (high : HighBranch M i (i+u-1))
    (sm : rk false (i+m) < rk true n)
    (base : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (link : HeartMatch M i a 1 u) (ia : i < a) (src : SourceBound M i a u) :
    (valuation (M.take b)).v (x+m) ≤ (valuation M).v (i+m) := by
  apply f.lower_source H hv h before il map bal ch high sm base
  intro c hc k hk
  obtain ⟨left,right⟩ := f.under H.std hv hc
  have := (mem_children hc).1
  have := (mem_children hk).1
  have kl := (mem_children hk).2
  rw [List.length_take] at kl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
  have eq : x+l+(a-x) = a+l := by omega
  have child : a+l ∈ children (M.take (a+u)) (c+(a-x)) := by
    rw [f.row hc,← eq];exact List.mem_map_of_mem hk
  rw [children_take,List.mem_filter] at child
  have lo : entry M 1 (a+l) < entry M 1 (a+m) :=
    lt_of_not_ge fun ge => f.low ⟨_,_,right.1,right.2,child.1,ge⟩
  have := f.inside
  have := (f.target.high _ f.right (by omega)).1
  have := bump_e1 right.2
  have rightLink : LowerLink M a (a+l) := .previous f.right
    (.previous right.1 (.single child.1 (by omega)) lo.le) (by omega)
  have layer := link.layer ia.le f.gap.size
  have old : l < u := by omega
  have link' := (layer.lower old (Nat.zero_le l)).mpr rightLink
  have bot := (layer.bot l old).symm.trans (grand_zero H.std right.1 right.2 child.1)
  rw [← (bal.closed c hc).2 _ hk,eq,show x+l+(i-x)=i+l by omega]
  exact src l (by omega) old link' bot



theorem BumpFrame.suffix (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : BumpFrame M p n rk x b a u m)
    (hr : rk true a < rk true n) (bal : BumpBalance M x b a u m) :
    Anc0 M (x+m) (x+(u-1)) := by
  have al := f.gap.room
  have := f.before
  have := f.inside
  have inc := (f.toIndexSlot.layer_weights H.std hv h hr f.source f.target f.len f.size al f.base).2.2.2
  have right := (f.common H.std hv).2
  have no := bal.stopped
  by_contra out
  have same (c) (hc : c ∈ children (M.take (x+u)) (x+m)) (k) (hk : k ∈ children (M.take (x+u)) c) :
      (valuation M).o (k+(a-x)) = (valuation (M.take (a+u))).o (k+(a-x)) := by
    have := (mem_children hc).1
    have := (mem_children hk).1
    have kl := (mem_children hk).2
    rw [List.length_take] at kl
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ k)
    have eq : x+l+(a-x) = a+l := by omega
    rw [eq]
    have child : a+l ∈ children (M.take (a+u)) (c+(a-x)) := by
      rw [f.row hc,← eq];exact List.mem_map_of_mem hk
    rw [children_take,List.mem_filter] at child
    have rb := (f.under H.std hv hc).2
    have lo : entry M 1 (a+l) < entry M 1 (a+m) :=
      lt_of_not_ge fun ge => f.low ⟨_,_,rb.1,rb.2,child.1,ge⟩
    have := (f.target.high _ f.right (by omega)).1
    have rank := (f.rank.rank h rb child.1).trans f.rank.small
    have le := rank_prefix_le H hv h hh rank (by omega : a+l < a+u) al.le le_rfl
    rw [List.take_length] at le
    apply le_antisymm _ le
    by_contra! gt
    have suf := grand_path H.std hv al f.target f.right rb child.1 (by omega) (by omega) gt f.last
    apply out
    apply (f.gap.anc (by omega : u-1 < u) (by omega : m ≤ u-1)).mpr
    rw [show a+(u-1)=a+u-1 by omega]
    exact ((anc0_of_child rb.1).trans (anc0_of_child child.1)).trans suf
  apply inc.ne
  apply congrArg weight
  unfold RowsAt
  rw [unchanged no (by omega)]
  change (bumps (M.take (a+u)) (a+m)).map _ = (bumps (M.take (a+u)) (a+m)).map _
  apply List.map_congr_left
  intro z hz
  rw [right] at hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
  rw [f.row hc,List.map_map,List.map_map]
  exact List.map_congr_left (fun k hk => (same _ hc _ hk).symm)


theorem BumpFrame.shallow (hs : standard M) (f : BumpFrame M p n rk x b a u m)
    (bal : BumpBalance M x b a u m) (sub : Anc0 M (x+m) (x+(u-1)))
    (on : Anc0 M x (x+u)) : Shallow M x u m := by
  have := f.len
  have := f.size
  have := f.inside
  have := f.deep
  by_cases act : Anc0 M (x+m) (x+u)
  · obtain ⟨c,hc,sub⟩ := child_toward act (by omega) (by omega)
    obtain rfl : c = x+u := by
      refine sub.le.eq_or_lt.resolve_right ?_
      intro lt
      exact (bal.closed c (by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true lt⟩)).1 sub
    refine .inr ⟨hc,nonbump_zero hs (f.source.high _ f.left (by omega)).2 hc ?_⟩
    intro eq
    have mem : x+u ∈ bumps (M.take b) (x+m) := mem_bumps.mpr
      ⟨by rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true f.len⟩,
       by rw [col_take _ f.len,bump_take _ (by omega),eq]⟩
    rw [bal.all,children_take,List.mem_filter] at mem
    exact lt_irrefl _ (of_decide_eq_true mem.2)
  obtain ⟨e,he,path⟩ := child_toward on
    (by omega) (by omega)
  left
  rcases path.le.lt_or_eq with lt|rfl
  swap
  · exact he
  have ne : e ≠ x+m := by rintro rfl;exact act path
  rcases anc0_total (anc_between path (x+(u-1)) (by omega) (by omega)) sub with e|e
  · exact (not_anc_sib he f.left ne e).elim
  exact (not_anc_sib f.left he ne.symm e).elim




theorem IndexBounds.layer_back (hs : standard M) (hv : Prior M)
    (br : HighBranch M x (x+u-1)) (bl : b < M.length)
    (zero : entry M 2 x = 0)
    (ch : x+m ∈ children M x) (tr : Triple M (x+m)) (len : m+3 < u) (length : x+u < b)
    (base : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ot : isOT ((valuation M).v i) = true)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (above : (valuation M).v a < (valuation (M.take b)).v (x+m))
    (e : (valuation M).v (i+m) = add ((valuation M).v i) (Om ((valuation M).v (i+(m+3)))))
    (e' : (valuation M).v (a+m) = add ((valuation M).v a) (Om ((valuation M).v (a+(m+3)))))
    (f : IndexBounds M x b i a (m+3)) : IndexBounds M x b i a m := by
  have := (mem_children ch).1
  obtain ⟨hi,top⟩ := br.high _ ch (by omega)
  obtain ⟨_,jump⟩ := tr.guide hs ch br zero (by omega) (by omega)
  have left := tr.take (by omega : x+m+2 < b)
  obtain ⟨pos,eq⟩ := left.value (Sibling.take hs) (hv _ bl).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      x+m ∈ children _ x)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  rw [left_jump hs hv bl (by omega : x+m+2+1 < b) jump,
    show x+m+2+1 = x+(m+3) by omega] at pos eq
  have good := isOT_psi_zz ((hv _ bl).1.1.ot_v _ (by rw [List.length_take];omega :
    x+(m+3) < (M.take b).length))
  have ome := omega_psi_zz ((z_le _).trans_lt pos).ne' good
  have fix := ab _ good (by rw [ome];exact above.trans_eq eq)
  rw [ome] at fix
  constructor
  · rw [eq,e',← f.eq]
    exact fix.symm
  rw [eq,e]
  refine (add_le_add_right _ ot good base).trans (add_le_add_left _ ?_)
  rcases f.le.lt_or_eq with lt|eq
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  rw [eq];exact le_rfl




structure LayerEnd (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (x b i a u m j : Nat) : Prop where
  trail : IndexTrail M x b i a m j
  frame : BumpFrame M p n rk x b a u j
  balance : BumpBalance M x b a u j
  shape : Shallow M x u j
  source : i+j ∈ children M i
  small : rk false (i+j) < rk true i

set_option maxHeartbeats 950000 in
theorem layer_trail_from (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s) (v : InnerEnd M y i a r u P)
    (gap : LayerGap M x a u) (slot : InnerSlot M x b y i k a u m E)
    (lower : Broad.BelowRank M rk (rk true y)) (sharp : Broad.Sharp M rk (rk true y))
    (low : LowBound M x b a u) (source : SourceBound M i a u)
    (le : m ≤ l) (run : IndexSlot M rk x b a u l)
    (child : i+l ∈ children M i) (sub : rk false (i+l) < rk true i) :
    ∃ z, l ≤ z ∧ LayerEnd M p n rk x b i a u l z := by
  have := v.long
  have := start.len
  have := start.before
  have := last.path.road.1.le
  have := last.heart.before
  have := gap.room
  have path := last.path.move last.toVisit
  have sm := last.path.rank.trans_lt small
  have hr := path.rank.trans_lt small
  have pre : x < i := by omega
  have il : i+u < M.length := by omega
  have len : u ≤ t := by omega
  have xl : x+u < b := by omega
  have active := anc_between start.active (x+u) (by omega) (by omega)
  have br := start.short_branch v.long len
  have ab := (path.absorbs H h hh prev small start.bot).2.2
  have base := (last.path.absorbs H h hh prev small start.bot).2.1
  rw [← start.same] at ab base
  have ot := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  obtain ⟨src,dst⟩ := v.maps H.std hv h small start.toInnerStart len last v.long le_rfl
  have leftMap := start.structural v.long len src
  have rightMap := start.structural v.long len dst
  have layer := (start.layer.prefix len).join (v.start.layer last.path.road.1.le il.le)
  suffices ∀ z q, u ≤ q+z → m ≤ q → IndexSlot M rk x b a u q →
      i+q ∈ children M i → rk false (i+q) < rk true i →
      ∃ e, q ≤ e ∧ LayerEnd M p n rk x b i a u q e by
    exact this u l (by omega) le run child sub
  intro z
  induction z with
  | zero => intro q l _ f;have := f.inside;omega
  | succ z ih =>
    intro q l mq f src' sub'
    rcases f.layer_shape H.std hv gap br v.target xl start.size rightMap with idx|⟨tr,lt⟩
    · have frame := idx.frame H hv h hh prev small lower start len last v gap slot low mq
      have guarded := frame.guarded H hv ht safe h hh prev small start end' front high last rep cut
      have bal := frame.balance H hv h hh guarded hr
        (fun g h' l => sharp g h' ((l.trans f.small).trans_le path.rank)) (frame.controls H.std hv)
      have sh := frame.shallow H.std bal (frame.suffix H hv h hh hr bal) active
      exact ⟨q,le_rfl,.last ⟨f.layer_equal H.std hv h hr br v.target xl start.size gap.room ab bal,
        frame.source_le H hv h pre il leftMap bal src' v.source (sub'.trans sm) base v.link
          last.heart.before source⟩,frame,bal,sh,src',sub'⟩
    have next := f.layer_advance H.std hv h hh hr active gap br v.target start.zero last.heart.bottom
      xl start.size ab tr lt
    have := next.inside
    have left := gap.toLayer.triple H.std lt f.right (by have := (v.target.high _ f.right (by omega)).1;omega) tr
    have other := layer.forward_triple H.std lt f.left
      (by have := (br.high _ f.left (by omega)).1;omega) left
    obtain ⟨src'',small',one⟩ := other.read_next H.std h hh v.source src' last.heart.zero il sm sub' next.inside
    have two := (tr.read_next H.std h hh v.target f.right last.heart.bottom gap.room hr f.small next.inside).2.2
    obtain ⟨e,le',tail⟩ := ih (q+3) (by omega) (by omega) next src'' small'
    have bound := tail.trail.bound.layer_back H.std hv br start.size start.zero f.left left
      next.inside xl base ot ab f.above one two
    exact ⟨e,by omega,.more bound left other tr tail.trail,tail.frame,tail.balance,tail.shape,tail.source,tail.small⟩

#print axioms layer_trail_from
#print axioms IndexBounds.layer_back
#print axioms BumpFrame.suffix
#print axioms BumpFrame.shallow
#print axioms BumpFrame.source_le
#print axioms IndexSlot.layer_equal
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
