import Inverse.VaultReturnTripleForce

/-! # The induction invariant for a run of upgraded siblings -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure TripleRun (M : Mat) (rk : Bool → Nat → Nat) (x b i k a u m : Nat) : Prop where
  left : x+m ∈ children M x
  right : i+m ∈ children M i
  inside : m < u
  before : Triple M (i+m) → i+m < k
  small : rk false (i+m) < rk true i
  lower : (valuation M).v (i+m) < (valuation (M.take b)).v (x+m)
  high : (valuation M).v a < (valuation (M.take b)).v (x+m)
  upper : (valuation (M.take b)).v (x+m) ≤
    shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+m))

theorem Triple.guide (hs : standard M) (f : Triple M c) (hc : c ∈ children M i)
    (branch : HighBranch M i t) (zero : entry M 2 i = 0) (le : c+3 ≤ t) (hl : t < M.length) :
    c+3 ∈ children M i ∧ upg M (c+2) = some (c+3) := by
  have := (mem_children hc).1
  have next := f.next hs hc (anc_between branch.path _ (by omega) le) (by omega)
  have := (branch.high _ hc (by omega)).1
  obtain ⟨mid,top⟩ := branch.high _ next le
  exact ⟨next,f.jump hs hc zero (by omega) next (by omega) top⟩

theorem Triple.before_counted (hs : standard M) (f : Triple M c) (hk : k ∈ CL M i)
    (le : c ≤ k) (hu : upg M d = some c) (hd : d < M.length) : c < k := by
  refine lt_of_le_of_ne le ?_
  rintro rfl
  have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp hk).2
  apply cnt.2
  constructor
  · rw [isUpg,List.any_eq_true]
    exact ⟨d,List.mem_range.mpr hd,decide_eq_true hu⟩
  rw [topped,(f.only hs).1]
  exact decide_eq_true f.shape

theorem HighBranch.level {D U : T} (hs : standard M) (hv : Prior M)
    (branch : HighBranch M x (b-1)) (hl : b < M.length)
    (le : D ≤ U) (abs : Absorbs ((valuation (M.take b)).v x) D)
    (abs' : Absorbs ((valuation (M.take b)).v x) U)
    (hc : c ∈ children M x) (cl : c < b) (lt : U < (valuation (M.take b)).v c) :
    LevelGap D U ((valuation (M.take b)).v c) := by
  obtain ⟨hi,ht⟩ := branch.high _ hc (by omega)
  have := (mem_children hc).1
  apply level_gap (Sibling.take hs) (hv _ hl).1.1 _ _ _ le abs abs' lt
  · rw [children_take,List.mem_filter];exact ⟨hc,decide_eq_true cl⟩
  · rw [entry_take M 1 (by omega),entry_take M 1 cl];omega
  rw [entry_take M 2 cl,ht]

variable {L B P : List T} {w : T}

theorem TripleRun.force (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : FinalReplay M x y b i a r u P)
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


#print axioms TripleRun.force
#print axioms Triple.before_counted
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
