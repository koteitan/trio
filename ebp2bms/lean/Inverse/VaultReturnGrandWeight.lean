import Inverse.VaultReturnGrandParent

/-! # The weight inequalities for an active high child at an arbitrary depth -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


open BumpAt

theorem RisingCall.peer (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z') :
    a+q ∈ children M (a+z') ∧ entry M 1 (a+q) = entry M 1 (a+z')+1 ∧
    entry M 2 (a+q) = 1 := by
  have := pt.old
  have := f.len
  have := f.size
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  have hq := f.gap.same.middle pt.old
  rw [if_pos (guard_child pt.child cur.left.guard (cur.left.high.trans (by omega)))] at hq
  have := f.gap.same.base f.gap.pos (by omega)
  have := cur.target.offset
  exact ⟨f.gap.same.child_inside hs f.gap.size.le pt.old pt.child,by omega,
    (e2_of_col (f.gap.same _ pt.old)).trans top⟩

theorem RisingCall.no_new (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z')
    (ch : x+u ∈ children M (x+q)) :
    ¬ New M (a+q) (a+u) := by
  have := f.gap.size
  have := pt.old
  intro new
  obtain ⟨j,hj,eq,path⟩ := new_path hs new (by omega) f.gap.size
  have peer := direct_peer hs f.gap pt.old ch ((anc0_of_child hj).trans path)
  obtain rfl : j = a+u := by
    by_contra ne
    exact not_anc_sib hj peer ne path
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  have gd := guard_child pt.child cur.left.guard (cur.left.high.trans (by omega))
  have mid := f.gap.same.middle pt.old
  rw [if_pos gd] at mid
  have := f.gap.same.depth pt.old
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.loc.2.1 _ _ top ch
  have := X.z2 (x+u)
  have := e0_of_col eq
  have := bump_e1 eq
  have : entry M 2 (a+u) = 1 := e2_of_col eq
  have drop := f.gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [heartCol,TRIO.collt] at drop
  split at drop <;> omega

theorem RisingCall.weights (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z')
    (index : RisingIndex M rk x b a u n z' q) :
    Pieces (RowsAt (M.take b) (x+q)) ∧ Pieces (RowsAt M (a+q)) ∧
    weight (RowsAt (M.take b) (x+q)) ≤ weight (RowsAt M (a+q)) ∧
    weight (RowsAt (M.take (a+u)) (a+q)) < weight (RowsAt M (a+q)) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.gap.size
  have := (mem_children pt.child).1
  have sm := index.gain.small
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,mid,bot⟩ := pt.peer H.std f cur
  have hp := par1_of_child (mem_children_iff.mp pt.child).2 (by omega)
  have peer := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have hl : x+q < (M.take b).length := by rw [List.length_take];omega
  have al : a+q < (M.take (a+u)).length := by rw [List.length_take];omega
  have size : a+q < M.length := by omega
  have sl := Sibling.take (i:=b) H.std
  have sr := Sibling.take (i:=a+u) H.std
  have gl := (hv _ f.size).1.1
  have gr := (hv _ f.gap.size).1.1
  have call := (h.rank _ size).2.2 (by omega)
  have step := call.2.2 (by omega)
  have ol := gl.ot_v _ ((mem_children pt.child).1.trans hl)
  have oa := h.sub _ ((mem_children ch).1.trans size) ((call.1 _ peer).trans sm)
  have prev : par (M.take (a+u)) 1 (a+q) = some (a+z') := by rw [par_take M 1 _ (by omega),peer]
  have root := read_prefix H.std hv (by omega : a+q < a+u) (mem_children ch).1 f.gap.size.le (.inl prev)
  have left : Pieces (RowsAt (M.take b) (x+q)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sl.1 sl.2) gl (mem_children hm).2)
  have right : Pieces (RowsAt M (a+q)) :=
    pieces_iff.mpr (fun j ch eq k hm =>
      ⟨h.out _ (mem_children hm).2 ((step j ch eq k hm).trans sm),o_psi_form h.cons (mem_children hm).2⟩)
  have old : Pieces (RowsAt (M.take (a+u)) (a+q)) :=
    pieces_iff.mpr (fun _ _ _ _ hm => single_o (consistent sr.1 sr.2) gr (mem_children hm).2)
  have lsub := subscript (consistent sl.1 sl.2) hl (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega)
    (by rw [par_take M 1 _ (by omega)];exact hp : par _ 1 _ = some (x+z')) ol left
  have rsub := subscript h.cons size (by omega) (by omega) peer oa right
  have osub := subscript (consistent sr.1 sr.2) al (by rw [entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega)];omega) prev (by rwa [root]) old
  have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := index.gain.gain
  have le : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (a+q) := index.gain.le
  rw [lsub,cur.target.same,rsub] at le
  rw [osub,root,rsub] at gain
  exact ⟨left,right,le_of_not_gt (fun gt => le.not_gt (add_lt_add_left _ gt)),
    lt_of_not_ge (fun bad => gain.not_ge (add_le_add_left _ bad))⟩


theorem RisingCall.grand_rank (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (pt : RisingCall M rk x b a u n z' l)
    (pos : entry M 1 (a+l) ≠ 0) (top : entry M 2 (a+l) ≠ 0)
    (under : Under (M.take (x+u)) (x+l) j) (ch : k ∈ children (M.take (x+u)) j) :
    rk true (k+(a-x)) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := (mem_children pt.child).1
  have ln : x+l < (M.take (x+u)).length := by rw [List.length_take];omega
  obtain ⟨lj,jl⟩ := mem_children under.1
  have peer : j+(a-x) ∈ children (M.take (a+u)) (a+l) := by
    rw [← show x+l+(a-x)=a+l by omega,f.link.kids _ (by omega) ln]
    exact List.mem_map_of_mem under.1
  have sub : k+(a-x) ∈ children (M.take (a+u)) (j+(a-x)) := by
    rw [f.link.kids _ (by omega) jl]
    exact List.mem_map_of_mem ch
  have eq := f.link.bump _ (by omega) ln j under.1 under.2
  have jl' := (mem_children peer).2
  rw [List.length_take] at jl'
  rw [show x+l+(a-x)=a+l by omega,col_take M (by omega),bump_take M (by omega)] at eq
  rw [children_take,List.mem_filter] at peer sub
  exact ((h.rank _ (by omega : a+l < M.length)).2.2 pos).2.2 top _ peer.1 eq _ sub.1


theorem direct_blocks (ch : u ∈ children M i) (ρ : Valn) :
    ∃ R, blocks M ρ i = blocks (M.take u) ρ i ++ R ∧
      (col M u = Ytosk.bump M i → R ≠ []) := by
  have := (mem_children ch).1
  obtain ⟨L,e⟩ := bumps_extend (by omega : i < u) M
  refine ⟨L.map (fun k => (children M k).map ρ.o),?_,?_⟩
  · change (bumps M i).map _ = (bumps (M.take u) i).map _ ++ _
    rw [e,List.map_append]
    apply congrArg (· ++ _)
    apply List.map_congr_left
    intro k mem
    have hk := (mem_bumps.mp mem).1
    rw [children_take,List.mem_filter] at hk
    have lt := of_decide_eq_true hk.2
    rw [children_take,List.filter_eq_self.mpr]
    exact fun j hj => decide_eq_true (ASib.child_lt_next_sib hk.1 ch lt hj)
  intro eq nil
  have mem : u ∈ bumps M i := mem_bumps.mpr ⟨ch,eq⟩
  rw [e,List.map_eq_nil_iff.mp nil,List.append_nil] at mem
  have := (mem_children (mem_bumps.mp mem).1).2
  rw [List.length_take] at this
  omega

#print axioms direct_blocks
#print axioms RisingCall.grand_rank
#print axioms RisingCall.no_new
#print axioms RisingCall.weights
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
