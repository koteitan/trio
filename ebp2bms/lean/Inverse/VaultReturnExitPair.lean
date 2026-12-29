import Inverse.VaultReturnMiddleSlot

/-! # The exit columns coincide up to truncation at the first difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem BranchExit.span (f : BranchExit (M.take b) i d c) :
    d ≤ c ∧ c < b ∧ Anc0 M d c ∧ Ytosk.par M 1 c = some i ∧ entry M 2 c = 0 ∧
      (c+1 < b → c+1 < M.length → c+1 ∈ children M i ∧ upg M c = some (c+1)) := by
  have size := f.size
  rw [List.length_take] at size
  have par := f.par
  have bot := f.bot
  rw [par_take M 1 c (by omega)] at par
  rw [entry_take M 2 (by omega)] at bot
  have path : Anc0 M d c := (anc0_congr_le (B:=c)
    (fun _ h => par_take M 0 _ (by omega : _ < b)) le_rfl).mp f.path
  refine ⟨path.le,by omega,path,par,bot,?_⟩
  intro lt hl
  obtain ⟨ch,jump⟩ := f.out.resolve_left (by rw [List.length_take];omega)
  rw [children_take,List.mem_filter] at ch
  exact ⟨ch.1,(upg_of_take jump).2⟩

theorem BranchExit.limit (f : BranchExit (M.take b) i d c) (bound : b ≤ M.length)
    (hd : d ∈ children M i)
    (path : Anc0 M d k) (kb : k < b) : k ≤ c := by
  obtain ⟨dc,cb,_,_,_,more⟩ := f.span
  by_contra! lt
  exact not_anc_sib hd (more (by omega) (by omega)).1 (by omega)
    (anc_between path _ (by omega) lt)

theorem exit_offsets (v : HeartMatch M x i r u)
    (xl : x+u ≤ b) (bl : b ≤ M.length) (il : i+u ≤ M.length)
    (left : BranchExit (M.take b) x (x+m) (x+q))
    (right : BranchExit (M.take (i+u)) i (i+m) (i+n)) :
    n < u ∧ m ≤ n ∧ n ≤ q ∧ (n+1 < u → n = q) := by
  obtain ⟨le,_,path,_,_,_⟩ := left.span
  obtain ⟨re,l,path',_,_,_⟩ := right.span
  have left' := left.child
  have right' := right.child
  rw [children_take,List.mem_filter] at left' right'
  have mapped : Anc0 M (x+m) (x+n) :=
    (v.ancestor (by omega : n ≤ u) (by omega : m ≤ n) (v.depth (by omega))).mpr path'
  have := left.limit bl left'.1 mapped (by omega)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro small
  by_contra ne
  have longer := anc_between path (x+(n+1)) (by omega) (by omega)
  have eq := (v.ancestor small.le (by omega : m ≤ n+1) (v.depth small)).mp longer
  have := right.limit il right'.1 eq (by omega)
  omega



structure ExitPair (M : Mat) (x b i a u m q r : Nat) : Prop where
  left : BranchExit (M.take b) x (x+m) (x+r)
  right : BranchExit (M.take (i+u)) i (i+m) (i+q)
  inside : q < u
  late : m < q
  order : q ≤ r
  same : q+1 < u → q = r
  leftMove : shf ((valuation (M.take b)).v x) ((valuation M).v a) ((valuation (M.take b)).v (x+r))
    ≠ (valuation (M.take b)).v (x+r)
  rightMove : shf ((valuation (M.take (i+u))).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q))
    ≠ (valuation (M.take (i+u))).v (i+q)

variable {L P : List T} {w : T}

theorem MiddleSlot.pair (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (f : MiddleSlot M (d+s) (d+t+1) i k a u m P w) :
    ∃ q l, ExitPair M (d+s) (d+t+1) i a u m q l := by
  obtain ⟨⟨l,ex,ml⟩,⟨b',ex',mr⟩⟩ := f.exits H hv h hh ctx rise eq last v hz
  have := ex.span.1
  have := ex'.span.1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ l)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ b')
  have := ctx.window.size
  have := ctx.window.before
  have := v.finish.size
  have := last.heart.before
  obtain ⟨lt,le,ord,same⟩ := exit_offsets v.start v.len.le (by omega) (by omega) ex ex'
  have := (v.source.high _ (cl_mem_children f.counted) (by have := f.inside;omega)).2
  exact ⟨q,l,ex,ex',lt,le.lt_of_ne (by rintro rfl;have := ex'.span.2.2.2.2.1;omega),ord,same,ml,mr⟩

#print axioms MiddleSlot.pair
#print axioms exit_offsets
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
