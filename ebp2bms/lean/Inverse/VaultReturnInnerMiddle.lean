import Inverse.VaultReturnInnerTripleRun

/-! # At an early loss the index is fixed and the argument must move -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem Triple.inner_start (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L [] w)
    (v : InnerEnd M y i a r u [])
    (start : StrictWindow M x b y t) (len : u ≤ t) (yi : y ≤ i)
    (front : kids (M.take b) x = B ++ Q)
    (f : Triple (M.take (i+u)) (i+1))
    (hc : CL (M.take (i+u)) i = [i+1]) (ck : i+1 < k)
    (lo : (valuation M).v a < (valuation (M.take (i+u))).v (i+1))
    (big : w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o (i+1))) :
    TripleRun M rk x b i k a u 1 := by
  have hs := H.std
  have := v.size
  have := start.len
  have := start.before
  have := start.rightLen
  have bl := start.size
  have branch := start.left
  have := last.heart.before
  have := v.long
  have sl := f.size
  rw [List.length_take] at sl
  have hl : i+u < M.length := by omega
  obtain ⟨R,eq,_⟩ := extend (x:=i) (c:=i+1) (A:=[]) (B:=[]) hs hv hl.le hc
  change CL M i = (i+1)::R at eq
  have mem : i+1 ∈ CL M i := by rw [eq];simp
  have ch := cl_mem_children mem
  have rc := rank_at_child h mem
  have right := f.lift
  have left := ((start.layer.prefix len).join (v.start.layer yi hl.le)).triple hs (by omega) ch
    (by have := (v.source.high _ ch (by omega)).1;omega) right
  have st := Sibling.take (i:=b) hs
  have old := Sibling.take (i:=i+u) hs
  have src := branch.first hs (by omega) (by omega)
  have lc : x+1 ∈ children (M.take b) x := by
    rw [children_take,List.mem_filter];exact ⟨src.child,decide_eq_true (by omega)⟩
  obtain ⟨A,he⟩ := first_counted st lc
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega),src.mid];omega)
  obtain ⟨T',sub⟩ := (last.path.move last.toVisit).sublist
  have total := front.trans (congrArg (· ++ Q) sub)
  let S := T' ++ Q
  rw [Divergence.kids,he,List.map_cons] at total
  have ew : w = Om ((valuation (M.take b)).v (x+1)) := by
    rw [← (List.cons.inj (show _ = w::S from total)).1,
      o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (mem_children lc).2,
      (left.take (by omega : x+1+2 < b)).empty st]
    rfl
  obtain ⟨t,T',drop,lt,_⟩ := last.drop
  rw [Divergence.kids,eq,List.map_cons,List.nil_append] at drop
  rw [← (List.cons.inj drop).1,(output h hh (mem_children ch).2 (rc.trans hr)).1,right.empty hs,ew] at lt
  have high := (last.tall w (by simp)).2.above
  rw [ew,Om,lev_psi] at high
  have gt := (strict_guard h last.heart.guard last.heart.before.ne'
    ((h.rank _ last.size).1.trans (last.smaller.trans hr))).trans lo
  rw [ew,o_cl_eq (consistent old.1 old.2) (hv _ hl).1.1 (by rw [List.length_take];omega :
    i+1 < (M.take (i+u)).length),sh_psi_gt gt] at big
  refine ⟨src.child,ch,v.long,fun _ => ck,(h.rank _ (mem_children ch).2).1.trans rc,?_,high,
    lev_le_of_le big⟩
  exact (psi_lt_psi_z_iff.mp lt).resolve_right (fun h => (lt_irrefl z) h.2)



theorem BeforeCut.inner_middle (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (bad : BeforeCut M i k a u P w) : MiddleCut M i k a u P w := by
  refine ⟨bad,?_⟩
  obtain ⟨D,e,he,dl,ck,lo,low,big,shape⟩ := bad.slot
  rcases shape with ⟨rfl,rfl,hi⟩|⟨level,l,hm,mid,bot,move⟩
  · have nil : D = [] := List.length_eq_zero_iff.mp dl
    rw [nil,List.nil_append] at he
    have hr := last.path.rank.trans_lt small
    have yi : y ≤ i := by
      rcases last.path.replay_root H.std hv h (by have := start.rightLen;omega) small with eq|⟨_,_,f⟩
      · omega
      · exact f.before.le
    have run := (triple_of_high (Sibling.take H.std) hi).inner_start H hv h hh hr last v start len yi front he ck lo big
    have prior : Before M p rk (rk true i) := fun nn h' => prev nn (h'.trans_le last.path.rank)
    obtain ⟨_,le,ab⟩ := last.path.absorbs H h hh prev small start.bot
    have ab' := ((last.path.move last.toVisit).absorbs H h hh prev small start.bot).2.2
    rw [← start.same] at le ab ab'
    exact (run.inner_impossible H hv ht h hh prior hr last v start len yi le ab ab').elim
  have hl := (mem_children (cl_mem_children hm)).2
  have := (mem_children (cl_mem_children hm)).1
  rw [List.length_take] at hl
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at mid
  rw [entry_take M 2 (by omega)] at bot
  have := v.size
  have := v.long
  have := last.heart.before
  have child := cl_mem_children (show e ∈ CL (M.take (i+u)) i by simp [he])
  have ci := (mem_children child).1
  rw [children_take,List.mem_filter] at child
  obtain ⟨high,_⟩ := v.source.high _ child.1 (by omega)
  have root := read_prefix H.std hv (by omega : e < i+u) ci (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp child.1).2 (by omega)))
  rw [root] at move
  exact ⟨D,e,he,dl,ck,lo,low,big,level,l,hm,mid,bot,move⟩


theorem MiddleCut.inner_align (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (len : u ≤ t)
    (front : kids (M.take b) x = B ++ Q)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (bad : MiddleCut M i k a u P w) :
    ∃ m, MiddleSlot M x b i k a u m P w := by
  have := start.rightLen
  have := start.len
  have := v.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have hy : y < M.length := by omega
  have hl := start.size
  obtain ⟨D,e,he,dl,ck,lo,low,big,level,l,hm,_,zero,_⟩ := bad.middle
  obtain ⟨S,full⟩ := (last.path.move last.toVisit).sublist
  rw [full,List.append_assoc,List.append_assoc,List.singleton_append] at front
  obtain ⟨m,A,_,pos,inside,rfl,al,la,_,_,target,copy⟩ := start.aligned_last H.std hv len v.long
    v.start il.le v.prior he front dl
  rw [start.same] at copy
  obtain ⟨R,er,_⟩ := extend H.std hv il.le he
  have mem : i+m ∈ CL M i := by simp [er]
  obtain ⟨e,T',drop,lt,_⟩ := last.drop
  rw [Divergence.kids,er,List.map_append,List.map_cons] at drop
  have below := (prefix_slot drop (by simpa using dl)).2.trans_lt lt
  have st := Sibling.take (i:=b) H.std
  rw [target,o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1
    (by rw [List.length_take];omega : x+m < (M.take (b)).length),lev_psi] at level
  refine ⟨m,pos,inside,ck,⟨A,al,la⟩,⟨D,he,dl⟩,mem,⟨l,hm,zero⟩,target,level,lo,below,
    low,big,?_,(low.trans_le big).ne'⟩
  have ov := h.sub _ hy ((h.rank _ hy).1.trans small)
  have sm := last.path.rank.trans_lt small
  have hi := last.heart.before.trans last.size
  have oi := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have oa := h.sub _ last.size ((h.rank _ last.size).1.trans (last.smaller.trans sm))
  have ge := (last.path.absorbs H h hh prev small start.bot).2.1
  have ot := (hv _ (by omega : y+u < M.length)).1.1.ot_o (y+m) (by rw [List.length_take];omega)
  have ow := (last.sorted.1 w (by simp)).1
  rw [copy,join_sh ov oi ge ot] at big
  rw [copy] at low
  rw [start.same]
  intro same
  exact big.not_gt ((sh_lt_sh ov oa v.ge ot ow ((le_sh ov oi ge ot).trans_lt low)).trans_eq same)





#print axioms BeforeCut.inner_middle
#print axioms MiddleCut.inner_align
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
