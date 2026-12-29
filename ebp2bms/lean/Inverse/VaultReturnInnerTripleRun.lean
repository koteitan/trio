import Inverse.VaultReturnLayerTriple

/-! # A run of raised three-column bumps cannot stop at a nested cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem TripleRun.inner_force (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : InnerEnd M y i a r u P)
    (iz : entry M 2 i = 0) (hl : i+u < M.length) (hr : rk true i < rk true n)
    (vu : isOT ((valuation M).v a) = true) (lt : (valuation M).v i < (valuation M).v a)
    (run : TripleRun M rk x b i k a u m)
    (gap : LevelGap ((valuation M).v i) ((valuation M).v a) ((valuation (M.take b)).v (x+m))) :
    Triple (M.take (i+u)) (i+m) := by
  have := H.len
  have := run.inside
  have := v.long
  have ch := run.right
  have ci := (mem_children ch).1
  obtain ⟨mid,top⟩ := v.source.high _ ch (by omega)
  have root := read_prefix H.std hv (by omega : i+m < i+u) ci hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  have low := (prior_v_le H.std hv (by omega : i+m < i+u) (by omega : i+u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : i+m < p)).2 (run.small.trans hr))
  apply gap.force (Sibling.take H.std) (hv _ hl).1.1
    (anc0_to_take v.source.path (by omega : i+u-1 < i+u))
    (by rw [List.length_take];omega) (by rw [entry_take M 2 (by omega),iz]) _ _ _ root vu lt
    (low.trans_lt run.lower) run.upper
  · rw [children_take,List.mem_filter];exact ⟨ch,decide_eq_true (by omega)⟩
  · rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  rw [entry_take M 2 (by omega),top]


theorem TripleRun.inner_advance (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (start : StrictWindow M x b y t) (len : u ≤ t) (yi : y ≤ i)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (run : TripleRun M rk x b i k a u m) :
    TripleRun M rk x b i k a u (m+3) := by
  have hs := H.std
  have := last.heart.before
  have := v.size
  have := start.len
  have bl := start.size
  have := start.rightLen
  have := start.before
  have layer := (start.layer.prefix len).join (v.start.layer yi (by omega))
  have := run.inside
  have hl : i+u < M.length := by omega
  have hi := last.heart.before.trans last.size
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans hr)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have vu := h.sub _ last.size sa
  have vi := h.sub _ hi ((h.rank _ hi).1.trans hr)
  obtain ⟨lm,lz⟩ := start.left.high _ run.left (by omega)
  have gap := level_gap (Sibling.take hs) (hv _ bl).1.1
    (show x+m ∈ children (M.take b) x by
      rw [children_take,List.mem_filter];exact ⟨run.left,decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),lz]) lt.le ab ab' run.high
  have short := run.inner_force H hv h hh v last.heart.zero hl hr vu lt gap
  have full := short.lift
  have sl := short.size
  rw [List.length_take] at sl
  have left := layer.triple hs (by omega) run.right
    (by have := (v.source.high _ run.right (by omega)).1;omega) full
  have l := left.take (by omega : x+m+2 < b)
  have st := Sibling.take (i:=i+u) hs
  have good := (hv _ hl).1.1
  have cl := run.left
  have cr := run.right
  obtain ⟨rm,rz⟩ := v.source.high _ cr (by omega)
  have old : i+m ∈ children (M.take (i+u)) i := by
    rw [children_take,List.mem_filter];exact ⟨cr,decide_eq_true (by omega)⟩
  have oldmid : entry (M.take (i+u)) 1 i < entry (M.take (i+u)) 1 (i+m) := by
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega
  have root := read_prefix hs hv (by omega : i+m < i+u) (mem_children cr).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp cr).2 (by omega)))
  obtain ⟨de,oldEq⟩ := short.value st good old oldmid (by rw [entry_take M 2 (by omega),rz])
  rw [root] at de oldEq
  obtain ⟨_,leftEq⟩ := l.value (Sibling.take hs) (hv _ bl).1.1
    (by rw [children_take,List.mem_filter];exact ⟨cl,decide_eq_true (by omega)⟩ : x+m ∈ children _ x)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),lz])
  obtain ⟨rd,dg,rightEq⟩ := full.ranked hs h hh cr (by omega) rz hr run.small
  obtain ⟨ck,bound⟩ := full.floor H hv ht h hh prev hr last cr rm (run.before full) rd dg
  obtain ⟨low,high,big⟩ := strip_triple vi vu (good.ot_v _ short.size) ((hv _ bl).1.1.ot_v _ l.size)
    le lt ab' de bound (run.high.trans_eq leftEq) (rightEq.symm.trans_lt (run.lower.trans_eq leftEq))
    (leftEq.symm.trans_le (run.upper.trans_eq (congrArg _ oldEq)))
  have cl' := left.next hs cl (anc_between start.active _ (by omega) (by omega)) (by omega)
  obtain ⟨jump,mid',top'⟩ := high_jump_take hs hv bl start.zero (left.parent cl (by omega))
    (left.leaf hs).1 cl' (by omega) (le.trans_lt lt) high
  have el := left_jump hs hv bl (by omega : x+m+2+1 < b) jump
  rw [el] at low high big
  have gap' := level_gap (Sibling.take hs) (hv _ bl).1.1
    (show x+m+3 ∈ children (M.take b) x by
      rw [children_take,List.mem_filter];exact ⟨cl',decide_eq_true (by omega)⟩)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact mid')
    (by rw [entry_take M 2 (by omega)];exact top') lt.le ab ab' high
  have more := gap'.more st good short old oldmid root vu lt big
  rw [List.length_take] at more
  obtain ⟨cr',jump'⟩ := full.guide hs cr v.source last.heart.zero (by omega) (by omega)
  have bot := (full.leaf hs).1
  have pos : entry M 1 (i+m+2) ≠ 0 := by rw [full.mid];omega
  have small := (((h.rank _ full.size).2.2 pos).2.1 bot _ jump').trans rd
  rw [upgraded h full.size (rd.trans hr) pos bot jump'] at low
  rw [left_jump hs hv hl (by omega : i+m+2+1 < i+u) jump'] at big
  exact ⟨cl',cr',by omega,fun f => f.before_counted hs last.child ck jump' full.size,
    small,low,high,big⟩



theorem TripleRun.inner_impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (start : StrictWindow M x b y t) (len : u ≤ t) (yi : y ≤ i)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (run : TripleRun M rk x b i k a u m) : False := by
  have reach (j : Nat) : TripleRun M rk x b i k a u (m+3*j) := by
    induction j with
    | zero => simpa using run
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.inner_advance H hv ht h hh prev hr last v start len yi le ab ab'
  have := (reach u).inside
  omega



#print axioms TripleRun.inner_impossible
#print axioms TripleRun.inner_advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
