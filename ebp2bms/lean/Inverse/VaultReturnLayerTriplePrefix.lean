import Inverse.VaultReturnBumpFrame

/-! # Bounds along a run of triples below a nested pivot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P R : List T} {w : T}
set_option maxHeartbeats 800000 in
theorem Visit.layer_prefix (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (step : Visit M rk i k a q L P w) (fit : Layer M x i t)
    (br : HighBranch M x (x+t-1)) (zero : entry M 2 x = 0)
    (len : x+t ≤ b) (bl : b < M.length)
    (total : kids (M.take b) x = (P ++ [w]) ++ R)
    (fixed : P.map (sh ((valuation (M.take b)).v x) ((valuation M).v a)) = P)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (ch : x+m ∈ children M x) (f : Triple M (x+m)) (l : m+2 < t) :
    i+m+3 ≤ k ∧ rk false (i+m+2) < rk true i ∧
    BoundIndex ((valuation (M.take b)).v x) ((valuation M).v a)
      ((valuation M).v (i+m+2)) ((valuation (M.take b)).v (x+m+2)) := by
  have hs := H.std
  have target : HighBranch M i (i+t-1) := by
    have := (mem_children ch).1
    refine ⟨?_,?_⟩
    · rw [show i+t-1=i+(t-1) by omega]
      apply (fit.anc (by omega : t-1 < t) (Nat.zero_le _)).mp
      simpa [show x+(t-1)=x+t-1 by omega] using br.path
    intro c hc le
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (mem_children hc).1.le
    have old : e < t := by omega
    have cl := (fit.child_iff hs old).mpr hc
    obtain ⟨hi,hz⟩ := br.high _ cl (by omega)
    have gd := le1_par1_up (le1_self ((mem_children cl).1.trans (mem_children cl).2))
      (par1_of_child (mem_children_iff.mp cl).2 (by omega)) (mem_children cl).2
    have := fit.along 0 e old gd
    simp only [Nat.add_zero] at this
    exact ⟨by omega,(fit.bot e old).trans hz⟩
  have := fit.size
  have iz : entry M 2 i = 0 := by
    rcases step.next with ⟨_,f,_⟩|⟨_,f⟩ <;> exact f.zero
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have := (mem_children ch).1
    have cr := (fit.child_iff hs (by omega : m < t)).mp ch
    obtain ⟨hm,hz⟩ := br.high _ ch (by omega)
    obtain ⟨rm,rz⟩ := target.high _ cr (by omega)
    have fr := fit.forward_triple hs l ch (by omega) f
    have bound : i+m < k ∧ rk false (i+m) < rk true i ∧
        BoundIndex ((valuation (M.take b)).v x) ((valuation M).v a)
          ((valuation M).v (i+m)) ((valuation (M.take b)).v (x+m)) := by
      by_cases first : m = 1
      · subst m
        exact step.first hs hv h hh hr bl (by omega) ⟨ch,hm,hz⟩ ⟨cr,rm,rz⟩ f fr
          (by omega) total fixed le
      obtain ⟨j,rfl,child,old⟩ := f.previous hs ch (by omega) hz first
      obtain ⟨before,small,cmp⟩ := ih j (by omega) child old (by omega)
      have child' := (fit.child_iff hs (by omega : j < t)).mp child
      have mid := (br.high _ child (by omega)).1
      have other := fit.forward_triple hs (by omega) child (by omega) old
      have jump := (old.guide hs child br zero (by omega) (by omega)).2
      have jump' := (other.guide hs child' target iz (by omega) (by omega)).2
      have pos : entry M 1 (i+j+2) ≠ 0 := by
        rw [other.mid,(target.high _ child' (by omega)).1];omega
      have bot := (other.leaf hs).1
      have sm := (((h.rank _ other.size).2.2 pos).2.1 bot _ jump').trans small
      rw [upgraded h other.size (small.trans hr) pos bot jump',
        left_jump hs hv bl (by omega : x+j+2+1 < b) jump] at cmp
      exact ⟨fr.before_counted hs step.child before jump' other.size,sm,cmp⟩
    obtain ⟨before,small,cmp⟩ := bound
    have valid := (hv _ bl).1.1
    have old := f.take (by omega : x+m+2 < b)
    obtain ⟨pos,repr⟩ := old.value (Sibling.take hs) valid
      (by rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩ :
        x+m ∈ children _ x)
      (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
      (by rw [entry_take M 2 (by omega),hz])
    obtain ⟨sm,gt,repr'⟩ := fr.ranked hs h hh cr (by omega) rz hr small
    obtain ⟨ck,lo⟩ := fr.visit_floor H hv ht h hh prev hr step cr rm before sm gt
    have hi := (mem_children cr).1.trans (mem_children cr).2
    have vi := h.sub _ hi ((h.rank _ hi).1.trans hr)
    have va := h.sub _ step.size ((h.rank _ step.size).1.trans (step.smaller.trans hr))
    rw [repr,repr'] at cmp
    exact ⟨ck,sm,cmp.strip (valid.ot_v _ (by rw [List.length_take];omega)) vi va
      (valid.ot_v _ old.size) le step.ge ab pos lo⟩



section
variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem InnerStart.step_fixed (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (start : InnerStart M x b y t)
    (prev : Before M p rk (rk true y)) (sm : rk true y < rk true n)
    (front : kids (M.take b) x = B ++ R)
    (pivotHigh : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (path : Chase M rk y B i L) (last : Visit M rk i k a q L P w) :
    P.map (sh ((valuation M).v y) ((valuation M).v a)) = P := by
  have := start.rightLen
  have := start.size
  have := H.len
  have all := path.move last
  obtain ⟨S,es⟩ := all.sublist
  have high := pivotHigh w (by rw [es];simp)
  rw [es,List.append_assoc,List.append_assoc,List.singleton_append] at front
  obtain ⟨D,c,F,he,rfl,rfl⟩ := map_split front
  have st := Sibling.take (i:=b) H.std
  have hm : c ∈ CL (M.take b) x := by simp [he]
  obtain ⟨parent,mem⟩ := start.mem
  have ot := h.sub _ (by omega : y < M.length) ((h.rank _ (by omega)).1.trans sm)
  have big : succ ((valuation (M.take b)).v x) < lev ((valuation (M.take b)).o c) := by
    obtain ⟨W,eq,le⟩ := high
    rw [start.same,eq,← add_one_eq_succ ot]
    exact add_lt_add_left _ ((by decide : one < omega one).trans_le le)
  obtain ⟨mid,top,_⟩ := high_in_prefix H.std hv safe start.size mem start.zero hm big
  have le := (last.tall ((valuation (M.take b)).o c) (by simp)).2.above
  have hl := (mem_children (cl_mem_children hm)).2
  rw [o_cl_eq (consistent st.1 st.2) (hv _ start.size).1.1 hl,lev_psi] at le
  rw [List.length_take] at hl
  have ha := (h.rank _ last.size).1.trans (all.rank.trans_lt sm)
  have u := h.sub _ last.size ha
  have gt := (all.absorbs H h hh prev sm start.bot).2.1
  rcases gt.lt_or_eq with gt|eq
  case inr =>
    rw [eq]
    refine Eq.trans ?_ (List.map_id _)
    exact List.map_congr_left (fun _ he => same_sh u (last.sorted.1 _ (List.mem_append_left _ he)).1)
  have abs := (all.absorbs H h hh prev sm start.bot).2.2
  have take : (M.take p).take b = M.take b := by rw [List.take_take,min_eq_left (by omega)]
  rw [← start.same] at abs gt ⊢
  rw [← take] at he abs gt le ⊢
  have := (mem_children (cl_mem_children hm)).1
  exact fixed_take (Sibling.take H.std) (prior_part hv p) H.pre ht
    (by rw [entry_take M 2 (by omega),start.zero]) (by rw [List.length_take];omega) he
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),top]) u gt abs le


end



section
variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

theorem StrictWindow.origin_layer (start : StrictWindow M x b y t)
    (old : u < t) (replay : y = i ∨ ∃ r v, Replay M y y i r v ∧ u < v) :
    Layer M x i (u+1) := by
  have init := start.layer.prefix (show u+1 ≤ t from old)
  rcases replay with rfl|⟨r,v,g,lt⟩
  · exact init
  exact init.join ((g.same.layer g.before.le g.size).prefix lt)

set_option maxHeartbeats 750000 in
theorem BumpFrame.guarded (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p))) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (small : rk true y < rk true n)
    (start : StrictWindow M x b y t) (end' : PathGuard M x b y t)
    (front : kids (M.take b) x = B ++ Q)
    (high : ∀ e ∈ B, Tall ((valuation M).v y) e)
    (last : LastRise M rk y B i k a L P w) (rep : InnerReplay M y i a r s)
    (cut : u = min t s)
    (f : BumpFrame M p n rk x b a u m) :
    BumpFrame.BumpGuard M x b a u m := by
  intro c hc leaf
  have path := last.path.move last.toVisit
  apply end'.follow H.std hv start path rep.final.toFit cut f.gap.room
  intro old bot hp dep lt
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := start.before
  have := start.rightLen
  have := start.len
  have := f.inside
  have ch := f.left
  have := (mem_children ch).1
  have hi := (f.source.high _ ch (by omega)).1
  have mid := T0H10Core.par1_row_eq_succ X.r1s hp
  have under := (f.under H.std hv hc).1
  have tr := triple_of_high H.std
    (show High M (x+m) from ⟨_,_,under.1,under.2,leaf,by omega⟩)
  have ec : c = x+m+1 := by simpa [(tr.only H.std).1] using under.1
  subst c
  have eq : u = m+2 := by
    have e : x+u = x+m+2 := by simpa [(tr.only H.std).2] using leaf
    omega
  have ms : m+2 = s := by omega
  clear cut
  subst u
  have tr' := start.layer.forward_triple H.std old ch (by omega) tr
  have ch' := (start.layer.child_iff H.std (by omega : m < t)).mp ch
  have left : entry M 0 (y+(m+2)) = entry M 0 y+3 := by
    rw [← Nat.add_assoc,X.r0p _ _ (mem_children_iff.mp tr'.grand).2,
      X.r0p _ _ (mem_children_iff.mp tr'.bumpChild).2,X.r0p _ _ (mem_children_iff.mp ch').2]
  have mid' : entry M 1 (y+(m+2)) = entry M 1 y+1 := by
    rw [← Nat.add_assoc,tr'.mid,(start.right.high _ ch' (by omega)).1]
  have dr := start.layer.depth _ old
  have fit : Fit M y a (r+1) (m+2) := by rw [show m+2=s by omega];exact rep.final.toFit
  obtain ⟨i',k',a',q,D',P',w',prior,step,tail,replay,bound⟩ :=
    path.inner_origin H.std hv h (by omega) small left mid' (tr'.leaf H.std).1 fit f.gap.room (by omega) lt
  have sm := prior.rank.trans_lt small
  have before : Before M p rk (rk true i') := fun nn l => prev nn (l.trans_le prior.rank)
  have fix := start.step_fixed H hv ht safe h hh prev small front high prior step
  have layer := start.origin_layer old replay
  have ge := (prior.absorbs H h hh prev small start.bot).2.1
  have ab := ((prior.move step).absorbs H h hh prev small start.bot).2.2
  rw [← start.same] at fix ge ab
  obtain ⟨S,es⟩ := (prior.move step).sublist
  rw [es,List.append_assoc] at front
  have v := step.layer_prefix H hv ht h hh before sm layer
    (start.short_branch (by omega) old) start.zero (by omega) start.size front fix ge ab ch tr (by omega)
  obtain ⟨e,g,em,ev⟩ := tail.guard_from (le1_self step.size)
  exact ⟨e,g,bound.trans_eq em.symm,ev.trans_lt v.2.2.above⟩
end

#print axioms BumpFrame.guarded
#print axioms Visit.layer_prefix
#print axioms InnerStart.step_fixed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
