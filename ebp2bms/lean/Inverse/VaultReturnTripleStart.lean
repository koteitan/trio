import Inverse.VaultReturnTripleStep

/-! # The first high summand cannot cross the target by shifting its subscript -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L P : List T} {w : T}

theorem first_counted (hs : standard M) (hc : i+1 ∈ children M i)
    (hi : entry M 1 i < entry M 1 (i+1)) : ∃ R, CL M i = (i+1)::R := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have cnt : Counted M i (i+1) := by
    refine ⟨fun he => hi.ne (bump_e1 he).symm,?_⟩
    rintro ⟨hu,ht⟩
    obtain ⟨b,hb,lt,_⟩ := previous X hc (upg_prev_of_topped X.toSInv.uat hu ht).2
    have := (mem_children (cl_mem_children hb)).1
    omega
  obtain ⟨A,B,eq⟩ := List.append_of_mem
    (show i+1 ∈ CL M i from List.mem_filter.mpr ⟨hc,decide_eq_true cnt⟩)
  have ord := cl_sorted M i
  rw [eq] at ord
  have nil : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c hm
    have := (List.pairwise_append.mp ord).2.2 _ hm _ List.mem_cons_self
    have := (mem_children (cl_mem_children (show c ∈ CL M i by rw [eq];simp [hm]))).1
    omega
  exact ⟨B,by rw [eq,nil];rfl⟩

theorem Triple.start (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n)
    (last : LastRise M rk y (kids (M.take b) x) i k a L [] w)
    (v : FinalReplay M x y b i a r u [])
    (branch : HighBranch M x (b-1)) (bl : b < M.length)
    (f : Triple (M.take (i+u)) (i+1))
    (hc : CL (M.take (i+u)) i = [i+1]) (ck : i+1 < k)
    (lo : (valuation M).v a < (valuation (M.take (i+u))).v (i+1))
    (big : w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o (i+1))) :
    TripleRun M rk x b i k a u 1 := by
  have hs := H.std
  have := v.finish.size
  have := v.len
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
  have left := v.start.triple hs (by omega) (by omega) ch
    (by have := (v.source.high _ ch (by omega)).1;omega) right
  have st := Sibling.take (i:=b) hs
  have old := Sibling.take (i:=i+u) hs
  have src := branch.first hs (by omega) (by omega)
  have lc : x+1 ∈ children (M.take b) x := by
    rw [children_take,List.mem_filter];exact ⟨src.child,decide_eq_true (by omega)⟩
  obtain ⟨A,he⟩ := first_counted st lc
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega),src.mid];omega)
  obtain ⟨S,total⟩ := (last.path.move last.toVisit).sublist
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



structure MiddleCut (M : Mat) (i k a u : Nat) (P : List T) (w : T) : Prop
    extends BeforeCut M i k a u P w where
  middle : ∃ D e, CL (M.take (i+u)) i = D ++ [e] ∧ D.length = P.length ∧ e < k ∧
    (valuation M).v a < (valuation (M.take (i+u))).v e ∧
    (valuation (M.take (i+u))).o e < w ∧
    w ≤ sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o e) ∧
    lev w = (valuation (M.take (i+u))).v e ∧
    ∃ l ∈ CL (M.take (i+u)) e, entry M 1 l = entry M 1 e ∧ entry M 2 l = 0 ∧
      sh ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).o l) ≠
        (valuation (M.take (i+u))).o l

theorem BeforeCut.middle (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (bad : BeforeCut M i k a u P w) : MiddleCut M i k a u P w := by
  refine ⟨bad,?_⟩
  obtain ⟨D,e,he,dl,ck,lo,low,big,shape⟩ := bad.slot
  rcases shape with ⟨rfl,rfl,hi⟩|⟨level,l,hm,mid,bot,move⟩
  · have nil : D = [] := List.length_eq_zero_iff.mp dl
    rw [nil,List.nil_append] at he
    have g := ctx.window
    have := g.before
    have := g.size
    have bl : d+t+1 < M.length := by omega
    have hr := last.path.rank.trans_lt ctx.small
    have br : HighBranch M (d+s) (d+t+1-1) := rise.branch H.std hz
    have run := (triple_of_high (Sibling.take H.std) hi).start H hv h hh hr last v br bl he ck lo big
    have prev : Before M p rk (rk true i) := fun nn h' => ctx.prior nn (h'.trans_le last.path.rank)
    obtain ⟨_,le,ab⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
    have ab' := ((last.path.move last.toVisit).absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
    rw [eq] at le ab ab'
    exact (run.impossible H hv ht h hh prev hr last v br
      (((g.same s ctx.within).2.2).trans rise.bottom) bl le ab ab').elim
  have hl := (mem_children (cl_mem_children hm)).2
  have := (mem_children (cl_mem_children hm)).1
  rw [List.length_take] at hl
  rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at mid
  rw [entry_take M 2 (by omega)] at bot
  have := v.finish.size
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

#print axioms BeforeCut.middle
#print axioms Triple.start
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
