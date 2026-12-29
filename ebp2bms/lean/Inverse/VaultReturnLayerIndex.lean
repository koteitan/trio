import Inverse.VaultReturnZeroTarget

/-! # Propagation of index growth at a layered cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem LayerGap.next_drop (hs : standard M) (g : LayerGap M x a (m+1))
    (hl : x+m+1 < M.length) (hz : entry M 2 (x+m) = 1)
    (ch : a+m+1 ∈ children M (a+m)) (mid : entry M 1 (a+m+1) = entry M 1 (a+m)) :
    x+m+1 ∈ children M (x+m) ∧ entry M 2 (a+m+1) < entry M 2 (x+m+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := g.depth m (by omega)
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have hd := g.last
  simp only [← Nat.add_assoc] at hd
  have h : entry M 0 (x+m) < entry M 0 (x+m+1) := by omega
  have left := mem_children_iff.mpr ⟨hl,par0_next h⟩
  have := X.r0p _ _ (mem_children_iff.mp left).2
  have := X.loc.2.1 _ _ hz left
  have alt := g.drop (by simp only [← Nat.add_assoc];omega) m (by omega) (anc0_of_child left)
  simp only [← Nat.add_assoc] at alt
  exact ⟨left,by omega⟩

theorem Triple.layer_plain (hs : standard M)
    (gap : LayerGap M x a (m+3)) (left : x+m+3 ∈ children M x)
    (ch : a+m ∈ children M a) (hi : entry M 1 a < entry M 1 (a+m))
    (zero : entry M 2 a = 0) (f : Triple M (a+m)) :
    upg M (a+m+2) = none := by
  cases e : upg M (a+m+2) with
  | none => rfl
  | some j =>
    obtain ⟨i,hp,hq,col',cases⟩ := upg_spec e
    rw [f.parent ch hi] at hp
    obtain rfl := Option.some.inj hp
    rcases cases with rfl|⟨ha,hb⟩
    · have := gap.room
      have child : a+(m+3) ∈ children M a := mem_children_iff.mpr
        ⟨gap.room,par0_of_upgshape hq (e0_of_col col')⟩
      exact ((gap.direct_drop hs left (anc0_of_child child)).2
        ⟨par1_entry_lt hq,(e2_of_col col').trans (by rw [zero])⟩).elim
    have less := upg_climb_e0 e (by omega)
    rw [show a+m+2+1 = a+m+3 by omega] at less
    have := e0_of_col col'
    have := (sInvXJ_std hs.1 hs.2).1.r0p _ _ (mem_children_iff.mp left).2
    have := gap.last
    simp only [← Nat.add_assoc] at this
    omega

theorem Triple.layer_further (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (small : rk false (a+m) < rk true a)
    (active : Anc0 M x (x+u)) (gap : LayerGap M x a u)
    (len : x+u < b) (bl : b < M.length) (l : m+2 < u)
    (cl : x+m ∈ children M x) (ch : a+m ∈ children M a)
    (hi : entry M 1 a < entry M 1 (a+m)) (top : entry M 2 (a+m) = 1)
    (bot : entry M 2 a = 0) (f : Triple M (a+m))
    (ne : (valuation (M.take (a+u))).v (a+m) ≠ (valuation M).v (a+m)) : m+3 < u := by
  by_contra! bound
  obtain rfl : u = m+3 := by omega
  have al := gap.room
  have other := gap.toLayer.triple hs l ch hi f
  have next := other.next hs cl active (by omega)
  have plain' := f.layer_plain hs gap next ch hi bot
  have eq := plain hs hv al.le (by omega : a+m+2 < a+(m+3)) (f.leaf hs).1 plain'
  have st := Sibling.take (i:=a+(m+3)) hs
  have old := f.take (by omega : a+m+2 < a+(m+3))
  have root := read_prefix hs hv (by omega : a+m < a+(m+3)) (mem_children ch).1 al.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 hi))
  have repr := (old.value st (hv _ al).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      a+m ∈ children _ a)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact hi)
    (by rw [entry_take M 2 (by omega),top])).2
  apply ne
  rw [repr,root,(f.ranked hs h hh ch hi top hr small).2.2,eq]



theorem IndexSlot.layer_advance (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (active : Anc0 M x (x+u)) (gap : LayerGap M x a u)
    (br : HighBranch M x (x+u-1)) (target : HighBranch M a (a+u-1))
    (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (len : x+u < b) (bl : b < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (f : IndexSlot M rk x b a u m)
    (tr : Triple M (a+m)) (l : m+2 < u) :
    IndexSlot M rk x b a u (m+3) := by
  have al := gap.room
  have cl := f.left
  have ch := f.right
  obtain ⟨hi,top⟩ := target.high _ ch (by omega)
  obtain ⟨lh,lz⟩ := br.high _ cl (by omega)
  have more := tr.layer_further hs hv h hh hr f.small active gap len bl l cl ch
    (by omega) top bot f.inc.ne
  have other := gap.toLayer.triple hs l ch (by omega) tr
  obtain ⟨next,jump⟩ := other.guide hs cl br zero (by omega) (by omega)
  obtain ⟨next',jump'⟩ := tr.guide hs ch target bot (by omega) (by omega)
  have st := Sibling.take (i:=a+u) hs
  have old := tr.take (by omega : a+m+2 < a+u)
  have root := read_prefix hs hv (by omega : a+m < a+u) (mem_children ch).1 al.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  obtain ⟨high,repr⟩ := old.value st (hv _ al).1.1
    (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
      a+m ∈ children _ a)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top])
  rw [root] at high repr
  have left := other.take (by omega : x+m+2 < b)
  obtain ⟨pos,eq⟩ := left.value (Sibling.take hs) (hv _ bl).1.1
    (by rw [children_take,List.mem_filter];exact ⟨cl,decide_eq_true (by omega)⟩ :
      x+m ∈ children _ x)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),lz])
  obtain ⟨rd,_,full⟩ := tr.ranked hs h hh ch (by omega) top hr f.small
  have cmp := strip_change ((hv _ bl).1.1.ot_v _ left.size) pos ab high
    (f.above.trans_eq eq) (repr.symm.trans_le (f.lower.trans_eq eq))
    (eq.symm.trans_le (f.upper.trans_eq full)) (repr.symm.trans_lt (f.inc.trans_eq full))
  have mid : entry M 1 (a+m+2) ≠ 0 := by rw [tr.mid];omega
  have z' := (tr.leaf hs).1
  have sm := (((h.rank _ tr.size).2.2 mid).2.1 z' _ jump').trans rd
  rw [left_jump hs hv bl (by omega : x+m+2+1 < b) jump,
    left_jump hs hv al (by omega : a+m+2+1 < a+u) jump',
    upgraded h tr.size (rd.trans hr) mid z' jump'] at cmp
  exact ⟨next,next',more,sm,cmp.1,cmp.2.1,cmp.2.2.1,cmp.2.2.2⟩





theorem IndexSlot.layer_shape {V U : T} (hs : standard M) (hv : Prior M)
    (gap : LayerGap M x a u) (br : HighBranch M x (x+u-1)) (target : HighBranch M a (a+u-1))
    (len : x+u < b) (bl : b < M.length) (step : Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U)
    (f : IndexSlot M rk x b a u m) :
    LowIndex M rk x b a u m ∨ (Triple M (a+m) ∧ m+2 < u) := by
  have := f.inside
  have al := gap.room
  have := (mem_children f.left).1
  obtain ⟨hm,hz⟩ := target.high _ f.right (by omega)
  obtain ⟨lh,lz⟩ := br.high _ f.left (by omega)
  obtain ⟨right,eq⟩ := bump_of_index_change hs hv f.right (by omega) hz (by omega) al f.inc.ne
  have X := (sInvXJ_std hs.1 hs.2).1
  have deeper : m+1 < u := by
    by_contra! le
    obtain rfl : u = m+1 := by omega
    have one : entry M 2 (a+m+1) = 1 := e2_of_col eq
    have := (gap.next_drop hs (by omega) lz right (bump_e1 eq)).2
    have := X.z2 (x+m+1)
    omega
  have := gap.before
  have nil : CL (M.take (x+u)) (x+m) = [] := by
    have e := step.cl (x+m) (by omega) (by rw [List.length_take];omega)
    rw [show x+m+(a-x) = a+m by omega] at e
    by_contra ne
    exact f.inc.ne (index_fixed hs hv al.le (by rw [e];simpa using ne)).symm
  have top := empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),lz]) nil
  have left : x+m+1 ∈ children M (x+m) := by
    have := gap.depth _ f.inside
    have e := gap.depth _ deeper
    simp only [← Nat.add_assoc] at e
    have := X.r0p _ _ (mem_children_iff.mp right).2
    exact mem_children_iff.mpr ⟨by omega,par0_next (by omega)⟩
  have shape := bump_of_topped (Sibling.take hs)
    (by rw [children_take,List.mem_filter];exact ⟨left,decide_eq_true (by omega)⟩ :
      x+m+1 ∈ children (M.take (x+u)) (x+m)) top
  rw [col_take M (by omega),bump_take M (by omega)] at shape
  by_cases high : High M (a+m)
  · have tr := triple_of_high hs high
    refine .inr ⟨tr,?_⟩
    by_contra! le
    obtain rfl : u = m+2 := by omega
    obtain ⟨child,drop⟩ := LayerGap.next_drop (m:=m+1) hs gap (by omega) (e2_of_col shape)
      tr.grand (tr.mid.trans (bump_e1 eq).symm)
    rw [grand_zero hs left shape child] at drop
    exact Nat.not_lt_zero _ drop
  exact .inl ⟨f,deeper,⟨left,shape⟩,⟨right,eq⟩,high⟩


theorem IndexSlot.layer_descend {V U : T} (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (active : Anc0 M x (x+u)) (gap : LayerGap M x a u)
    (br : HighBranch M x (x+u-1)) (target : HighBranch M a (a+u-1))
    (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (len : x+u < b) (bl : b < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (step : Structural.BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) V U) (f : IndexSlot M rk x b a u m) :
    ∃ j, m ≤ j ∧ LowIndex M rk x b a u j := by
  suffices ∀ z m, u ≤ m+z → IndexSlot M rk x b a u m →
      ∃ j, m ≤ j ∧ LowIndex M rk x b a u j from this u m (by omega) f
  intro z
  induction z with
  | zero =>
    intro m le run
    have := run.inside
    omega
  | succ z ih =>
    intro m le run
    rcases run.layer_shape hs hv gap br target len bl step with done|⟨tr,l⟩
    · exact ⟨_,le_rfl,done⟩
    have next := run.layer_advance hs hv h hh hr active gap br target zero bot len bl ab tr l
    obtain ⟨j,hj,low⟩ := ih (m+3) (by omega) next
    exact ⟨j,by omega,low⟩


#print axioms IndexSlot.layer_descend
#print axioms IndexSlot.layer_shape
#print axioms IndexSlot.layer_advance
#print axioms LayerGap.next_drop
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
