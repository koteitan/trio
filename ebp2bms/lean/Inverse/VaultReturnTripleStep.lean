import Inverse.VaultReturnTripleRun

/-! # A reversed index comparison propagates to the next sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L P : List T} {w : T}

theorem TripleRun.advance (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (branch : HighBranch M x (b-1)) (zero : entry M 2 x = 0) (bl : b < M.length)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (run : TripleRun M rk x b i k a u m) :
    TripleRun M rk x b i k a u (m+3) := by
  have hs := H.std
  have := last.heart.before
  have := v.finish.size
  have := v.len
  have := run.inside
  have hl : i+u < M.length := by omega
  have hi := last.heart.before.trans last.size
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans hr)
  have lt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have vu := h.sub _ last.size sa
  have vi := h.sub _ hi ((h.rank _ hi).1.trans hr)
  have gap := branch.level hs hv bl lt.le ab ab' run.left (by omega) run.high
  have short := run.force H hv h hh v last.heart.zero hl hr vu lt gap
  have full := short.lift
  have sl := short.size
  rw [List.length_take] at sl
  have left := v.start.triple hs (by omega) (by omega) run.right
    (by have := (v.source.high _ run.right (by omega)).1;omega) full
  have l := left.take (by omega : x+m+2 < b)
  have st := Sibling.take (i:=i+u) hs
  have good := (hv _ hl).1.1
  have cl := run.left
  have cr := run.right
  obtain ⟨lm,lz⟩ := branch.high _ cl (by omega)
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
  obtain ⟨cl',jump⟩ := left.guide hs cl branch zero (by omega) (by omega)
  have el := left_jump hs hv bl (by omega : x+m+2+1 < b) jump
  rw [el] at low high big
  have gap' := branch.level hs hv bl lt.le ab ab' cl' (by omega) high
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



theorem TripleRun.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (branch : HighBranch M x (b-1)) (zero : entry M 2 x = 0) (bl : b < M.length)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (run : TripleRun M rk x b i k a u m) : False := by
  have reach (j : Nat) : TripleRun M rk x b i k a u (m+3*j) := by
    induction j with
    | zero => simpa using run
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact ih.advance H hv ht h hh prev hr last v branch zero bl le ab ab'
  have := (reach u).inside
  omega

#print axioms TripleRun.impossible
#print axioms TripleRun.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
