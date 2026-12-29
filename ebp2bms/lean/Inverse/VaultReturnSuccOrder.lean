import Inverse.VaultReturnSuccBound

/-! # Lexicographic order of successor tails after arbitrary higher summands -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

theorem Outrun.unprefix (win : Outrun (B ++ L) (B ++ R)) : Outrun L R := by
  induction B with
  | nil => exact win
  | cons a B ih =>
    apply ih
    rcases win with ⟨x,l,e⟩|⟨P,l,r,y,x,el,er,lt⟩
    · exact .inl ⟨x,l,(List.cons.inj e).2⟩
    cases P with
    | nil => exact (lt.ne (((List.cons.inj er).1).symm.trans (List.cons.inj el).1)).elim
    | cons b P => exact .inr ⟨P,l,r,y,x,(List.cons.inj el).2,(List.cons.inj er).2,lt⟩

theorem Outrun.prefix_rewrite {V : T} (hl : Row (B ++ L)) (hr : Row (B ++ R))
    (wins : Outrun L R) (hit : spArg V z (sumN (B ++ L)) ≤ spArg V z (sumN (B ++ R))) :
    ∃ P l r w e x u b, L = P ++ psi w e z::l ∧ R = P ++ x::r ∧
      x < psi w e z ∧ psi u b z ∈ x::r ∧ V ≤ u ∧ u < w ∧
      step V (spArg V z (sumN (B ++ P))) w e z ≤ b := by
  rcases wins with ⟨x,l,rfl⟩|⟨P,l,r,y,x,rfl,rfl,lt⟩
  · obtain ⟨_,w,e,rfl⟩ := hl.1 x (by simp)
    exact (hit.not_gt (Divergence.compare hl hr
      ⟨B++R,l,[],w,e,by rw [List.append_assoc],by simp,by intro _ _ hm;cases hm⟩)).elim
  obtain ⟨_,w,e,rfl⟩ := hl.1 y (by simp)
  rw [← List.append_assoc] at hr
  by_contra! no
  apply hit.not_gt
  apply Divergence.compare hl (by rw [← List.append_assoc];exact hr)
  refine ⟨B++P,l,x::r,w,e,by rw [List.append_assoc],by rw [List.append_assoc],
    of_first (row_append (a:=V) hr).1 lt ?_⟩
  intro u b hm _ ge low
  exact no P l r w e x u b rfl rfl lt hm ge low

set_option maxHeartbeats 800000 in
theorem SuccSlot.order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (small : r < rk true n) (f : SuccSlot M i c B) (zero : entry M 2 i = 0)
    (hr : rk true i ≤ r) (row : Row (B ++ L)) (bound : ∀ e ∈ L, lev e ≤ succ ((valuation M).v i))
    (hit : spArg ((valuation M).v i) z (sumN (B ++ L)) ≤ argAt M i) :
    ¬ Outrun (B ++ L) (kids M i) := by
  suffices ∀ j i, rk true i < j → ∀ c L, SuccSlot M i c B → entry M 2 i = 0 → rk true i ≤ r →
      Row (B ++ L) → (∀ e ∈ L, lev e ≤ succ ((valuation M).v i)) →
      spArg ((valuation M).v i) z (sumN (B ++ L)) ≤ argAt M i → ¬ Outrun (B ++ L) (kids M i) by
    exact this _ i (Nat.lt_succ_self _) c L f zero hr row bound hit
  intro j
  induction j with
  | zero => intro _ lt;omega
  | succ j ih =>
    intro i lt c L slot bot hr row bound hit win
    have hi := (mem_children slot.child).1.trans (mem_children slot.child).2
    have sm := hr.trans_lt small
    have prev : Before M p rk (rk true i) := fun nn gt => prior nn (gt.trans_le hr)
    obtain ⟨S,read⟩ := slot.read H.std hv
    have right := earlier_row h hh hi sm
    change spArg _ _ _ ≤ spArg ((valuation M).v i) z (sumN (kids M i)) at hit
    rw [read] at right win hit
    obtain ⟨P,l,R,w,e,x,u,b,el,er,drop,hm,ge,low,big⟩ :=
      win.unprefix.prefix_rewrite (V:=(valuation M).v i) row right hit
    have above : w ≤ succ ((valuation M).v i) := bound (psi w e z) (by rw [el];simp)
    have er' : kids M i = (B ++ P) ++ x::R := by rw [read,er,List.append_assoc]
    have eq := ge.antisymm (lt_succ_iff.mp (low.trans_le above))
    obtain rfl := eq
    have member : psi ((valuation M).v i) b z ∈ kids M i := by rw [er'];exact List.mem_append_right _ hm
    obtain ⟨k,hk,ek⟩ := List.mem_map.mp member
    have child := cl_mem_children hk
    have kl := (mem_children child).2
    have rank := rank_at_child h hk
    have ho := (output h hh kl (rank.trans sm)).1
    rw [ek] at ho
    obtain ⟨same,rfl,_⟩ := psi.inj ho
    have mid : entry M 1 i = entry M 1 k := by
      rcases lt_trichotomy (entry M 1 i) (entry M 1 k) with up|e|down
      · exact ((h.higher _ k i le_rfl (((h.rank _ kl).1.trans rank).trans sm)
          kl (by omega) (par1_of_child (mem_children_iff.mp child).2 up)).ne same).elim
      · exact e
      exact ((child_below_parent H h hh prev child ((h.rank _ kl).1.trans rank) sm down).ne same.symm).elim
    have peer : Immediate M i k := ⟨child,mid,bot,flat_zero H.std bot mid.ge child⟩
    have short : Row ((B ++ P) ++ [psi w e z]) := by
      apply initial_row (R:=l)
      simpa only [el,List.append_assoc,List.singleton_append] using row
    have no := peer.no_above_loss H hv h hh same prior lower sharp hr rank small
    rw [er',← same] at no
    have hit' : spArg ((valuation M).v i) z (sumN ((B ++ P) ++ [psi w e z])) ≤ argAt M k := by
      rw [row_step short low low]
      exact big
    have next : Outrun ((B ++ P) ++ [psi w e z]) (kids M k) :=
      of_not_not fun ne => no (late_loss drop (row_level short low) ne)
    rw [List.append_assoc] at short hit' next
    obtain ⟨d,dslot⟩ := slot.advance H hv h hh sm short
      (.inr ⟨P,[],R,_,_,rfl,er,drop⟩) peer sharp (rank.trans_le hr) same hit'
    apply ih k (by omega) d _ dslot peer.bottom (rank.le.trans hr) short _ _ next
    · rw [← same]
      rw [show L = (P ++ [psi w e z]) ++ l by simp [el]] at bound
      exact fun _ he => bound _ (List.mem_append_left _ he)
    · rw [← same];exact hit'


#print axioms SuccSlot.order
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
