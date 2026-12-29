import Inverse.VaultReturnZeroPair

/-! # Transfer of a rising child and order at a successor slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroPair.rise_iff (pair : ZeroPair M x b a r u m l) (gd : TRIO.le1 M x (x+m)) :
    entry M 1 (x+m) < entry M 1 (x+l) ↔ entry M 1 (a+m) < entry M 1 (a+l) := by
  have left := pair.gap.same.middle pair.inside
  have right := pair.gap.same.middle pair.old
  rw [if_pos gd] at left
  constructor
  · intro hi
    rw [if_pos (guard_child pair.left.child gd ((guard_mid_le gd).trans_lt hi))] at right
    omega
  split at right <;> omega

theorem ZeroChild.successor (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true i < rk true n) (ch : ZeroChild M i k)
    (up : entry M 1 i < entry M 1 k) :
    lev ((valuation M).o k) = succ ((valuation M).v i) := by
  have mem : k ∈ CL M i := List.mem_filter.mpr ⟨ch.child,decide_eq_true (counted_zero ch.endZero)⟩
  obtain ⟨ik,kl⟩ := mem_children ch.child
  have ri := (h.rank _ (ik.trans kl)).1.trans sm
  rw [(output h hh kl ((rank_at_child h mem).trans sm)).1,lev_psi,
    raised_one H h ch.child ri ch.endZero up,add_one_eq_succ (h.sub _ (ik.trans kl) ri)]

theorem ZeroChild.take (ch : ZeroChild M i k) (kb : k < b) : ZeroChild (M.take b) i k := by
  have := (mem_children ch.child).1
  exact ⟨by rw [children_take,List.mem_filter];exact ⟨ch.child,decide_eq_true kb⟩,
    by rw [entry_take M 2 (by omega),ch.bot],by rw [entry_take M 2 kb,ch.endZero]⟩

theorem ZeroChild.prior_succ (hs : standard M) (hv : Prior M) (safe : PriorSafe M)
    (bl : b < M.length) (parent : i ∈ CL (M.take b) q)
    (ch : ZeroChild M i k) (kb : k < b) (up : entry M 1 i < entry M 1 k) :
    lev ((valuation (M.take b)).o k) = succ ((valuation (M.take b)).v i) := by
  obtain ⟨_,_,H,h,hh,_⟩ := safe.at_child hs hv bl parent
  have := (mem_children ch.child).1
  exact (ch.take kb).successor H h hh (rank_at_child h parent)
    (by rw [entry_take M 1 kb,entry_take M 1 (by omega)];exact up)

theorem ZeroChild.compare_succ (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk (rk true i)) (lower : Broad.BelowRank M rk (rk true i))
    (sharp : Broad.Sharp M rk (rk true i)) (sm : rk true i < rk true n)
    (ch : ZeroChild M i k) (up : entry M 1 i < entry M 1 k)
    {A : List Nat} (ed : CL M i = A ++ k::D)
    (row : Row (A.map (valuation M).o ++ E::L))
    (level : lev E = succ ((valuation M).v i))
    (hit : spArg ((valuation M).v i) z (sumN (A.map (valuation M).o ++ E::L)) ≤ argAt M i) :
    ¬ Outrun (E::L) ((valuation M).o k::D.map (valuation M).o) := by
  have slot := SuccSlot.of_cl H.std hv ch.child ch.endZero up ed
  have bound : ∀ e ∈ E::L, lev e ≤ succ ((valuation M).v i) := by
    intro e he
    rw [← level]
    rcases List.mem_cons.mp he with rfl|he
    · exact le_rfl
    exact lev_le_of_le ((List.pairwise_cons.mp (row_append (a:=z) row).1.2).1 _ he)
  have no := slot.order H hv h hh prior lower sharp sm ch.bot le_rfl row bound hit
  rw [Divergence.kids,ed,List.map_append,List.map_cons] at no
  exact Outrun.cancel no


#print axioms ZeroChild.compare_succ
#print axioms ZeroPair.rise_iff
#print axioms ZeroChild.prior_succ
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
