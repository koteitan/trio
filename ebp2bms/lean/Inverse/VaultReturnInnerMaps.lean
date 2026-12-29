import Inverse.VaultReturnInnerSlot

/-! # Branch maps for chases starting at the inner root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem Crossing.root_map (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (sm : rk true i < rk true n)
    (step : Crossing M rk i k a q P w) (same : HeartMatch M i a q u)
    (hl : a+u ≤ M.length) (hu : 1 < u)
    (root : (valuation (M.take (i+u))).v i = (valuation M).v i) :
    BranchStep M i a u ((valuation M).v i) ((valuation M).v a) := by
  obtain ⟨b,f⟩ := step.next.fit hs
  rcases step.next with ⟨rfl,z',ev⟩|⟨rfl,z'⟩
  · have copy : Aligned M i a u := (plain_match f.depth).mp same
    rw [ev]
    exact plain_step hs hv f.before (by omega) hl z'.zero z'.bottom copy (z'.deep_left f.before copy)
      (z'.synced hs hv hl copy u le_rfl) root
  obtain ⟨b',rfl⟩ := Nat.exists_eq_add_of_le f.before.le
  exact z'.branchStep hs hv h ((h.rank _ step.size).1.trans (step.smaller.trans sm))
    (by decide) same hl hu

theorem Chase.root_map (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hy : y+u < M.length) (hr : rk true y < rk true n)
    (path : Chase M rk y B i L) (match' : HeartMatch M y i r u) (hl : i+u ≤ M.length) (hu : 1 < u)
    (root : (valuation (M.take (y+u))).v y = (valuation M).v y) :
    BranchStep M y i u ((valuation M).v y) ((valuation M).v i) := by
  have yl : y < M.length := by omega
  have base := h.sub _ yl ((h.rank _ yl).1.trans hr)
  induction path generalizing r with
  | start =>
    have good := (hv _ hy).1.1
    refine ⟨root,0,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intros;simp
    · intros;simp
    · intros;assumption
    · intros;assumption
    · intros;assumption
    · intros;rfl
    · intro c hc l g
      have ge := guard_high (Sibling.take hs) good g hc
      rw [root] at ge
      rw [Nat.add_zero,same_sh base (good.ot_o _ l),same_shf base (good.ot_v _ l) ge.le]
      exact ⟨rfl,rfl⟩
    intros;exact ⟨rfl,rfl⟩
  | @move i k a q D P w path step ih =>
    obtain ⟨b,f⟩ := step.next.fit hs
    have := f.before
    have sm := path.rank.trans_lt hr
    rcases path.replay_root hs hv h yl hr with eq|⟨r',t',v⟩
    · subst i
      have := f.maximal match' hl
      exact step.toCrossing.root_map hs hv h sm (fun _ h' => f.same _ (by omega)) hl hu root
    have := (v.toFit.join f).maximal match' hl
    have := v.before
    have eq := ih (r:=r') (fun _ h' => v.same _ (by omega)) (by omega)
    have hi : i < M.length := by omega
    have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
    exact eq.join hv (step.toCrossing.root_map hs hv h sm (fun _ h' => f.same _ (by omega)) hl hu eq.1)
      v.before (by omega) (r:=r') (fun _ h' => v.same _ (by omega)) base ot v.ge

theorem InnerStart.root (hs : standard M) (hv : Prior M) (start : InnerStart M x b y t)
    (long : 1 < u) (le : u ≤ t) :
    (valuation (M.take (y+u))).v y = (valuation M).v y := by
  have := start.rightLen
  obtain ⟨c,hc,_⟩ := child_toward start.right.path (by omega) (by omega)
  have first := first_child hc
  have := (start.right.high _ first (by omega)).1
  exact high_read hs hv (by omega) long first (by omega)

theorem InnerEnd.maps (hs : standard M) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true y < rk true n)
    (start : InnerStart M x b y t) (le : u ≤ t)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P)
    (pos : 1 < q) (l : q ≤ u) :
    BranchStep M y i q ((valuation M).v y) ((valuation M).v i) ∧
    BranchStep M y a q ((valuation M).v y) ((valuation M).v a) := by
  have := start.rightLen
  have := v.size
  have := last.heart.before
  have root := start.root hs hv pos (l.trans le)
  exact ⟨last.path.root_map hs hv h (by omega) hr (r:=r) (fun _ lt => v.start _ (lt.trans_le l))
    (by omega) pos root,(last.path.move last.toVisit).root_map hs hv h (by omega) hr (r:=r+1)
      (fun _ lt => v.finish _ (lt.trans_le l)) (by omega) pos root⟩


#print axioms InnerEnd.maps
#print axioms Chase.root_map
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
