import Inverse.VaultReturnLowAnchor

/-! # Order after an arbitrary initial segment when the next term is at most a successor -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

set_option maxHeartbeats 800000 in
theorem LowAnchor.order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (small : r < rk true n) (f : LowAnchor M i c B) (zero : entry M 2 i = 0)
    (hr : rk true i ≤ r) (row : Row (B ++ L)) (bound : ∀ e ∈ L, lev e ≤ succ ((valuation M).v i))
    (hit : spArg ((valuation M).v i) z (sumN (B ++ L)) ≤ argAt M i) :
    ¬ Outrun (B ++ L) (kids M i) := by
  suffices ∀ j i, rk true i < j → ∀ c L, LowAnchor M i c B → entry M 2 i = 0 → rk true i ≤ r →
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
    have size : c+1 < M.length := by
      by_contra! last
      have cl := (mem_children slot.child).2
      have end' : c+1 = M.length := by omega
      have before := slot.before
      have cut := cl_snoc H.std hv slot.child (zero_take slot.child slot.top (Nat.lt_succ_self c))
      rw [end',List.take_length] at before cut
      rw [Divergence.kids,cut,List.map_append,List.map_singleton,before] at read
      have empty := (List.cons.inj (List.append_cancel_left read)).2
      rw [← empty] at er
      have len := congrArg List.length er
      simp only [List.length_cons,List.length_nil,List.length_append] at len
      have nil : P = [] := List.length_eq_zero_iff.mp (by omega)
      rw [nil,List.nil_append] at er
      rw [← er] at hm
      have out := List.mem_singleton.mp hm
      have none : CL M c = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨ce,l⟩ := mem_children (cl_mem_children he)
        omega
      have hc : c ∈ CL M i := List.mem_filter.mpr ⟨slot.child,decide_eq_true (counted_zero slot.top)⟩
      rw [(output h hh cl ((rank_at_child h hc).trans sm)).1,none] at out
      have eb : b = z := (psi.inj out).2.1
      have hot := (row.1 (psi w e z) (by rw [el];simp)).1
      rw [eb] at big
      exact (z_le _).not_gt ((lt_step hot z).trans_le big)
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
      (.inr ⟨P,[],R,_,_,rfl,er,drop⟩) peer sharp (rank.trans_le hr) same size hit'
    apply ih k (by omega) d _ dslot peer.bottom (rank.le.trans hr) short _ _ next
    · rw [← same]
      rw [show L = (P ++ [psi w e z]) ++ l by simp [el]] at bound
      exact fun _ he => bound _ (List.mem_append_left _ he)
    · rw [← same];exact hit'



theorem successor_order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (small : r < rk true n) (hi : i < M.length) (zero : entry M 2 i = 0)
    (hr : rk true i ≤ r) (row : Row (B ++ e::L)) (bound : lev e ≤ succ ((valuation M).v i))
    (eq : kids M i = B ++ R)
    (hit : spArg ((valuation M).v i) z (sumN (B ++ e::L)) ≤ argAt M i) :
    ¬ Outrun (e::L) R := by
  intro win
  have sm := hr.trans_lt small
  have right := earlier_row h hh hi sm
  cases R with
  | nil =>
    change _ ≤ spArg _ _ (sumN (kids M i)) at hit
    rw [eq] at right hit
    obtain ⟨_,w,t,rfl⟩ := row.1 e (by simp)
    exact hit.not_gt (Divergence.compare row right ⟨B,L,[],w,t,rfl,rfl,by intro _ _ hm;cases hm⟩)
  | cons x R =>
    obtain ⟨e',T',he,le⟩ := win.leading
    cases he
    obtain ⟨A,c,D,ed,fix,rfl⟩ := map_split eq
    have mem : c ∈ CL M i := by simp [ed]
    have ch := cl_mem_children mem
    have bot : entry M 2 c = 0 := by
      by_contra ne
      obtain ⟨W,hv',hw⟩ := positive_increment h sm mem (row_two H.std mem ne) ne
      have ge := (lev_le_of_le le).trans bound
      rw [(output h hh (mem_children ch).2 ((rank_at_child h mem).trans sm)).1,lev_psi,hv',
        ← add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans sm))] at ge
      exact ge.not_gt (add_lt_add_left _ ((by decide : one < omega one).trans_le hw))
    have slot := LowAnchor.of_cl H.std hv ch bot ed
    rw [fix] at slot
    have no := slot.order H hv h hh prior lower sharp small zero hr row (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact bound
      exact (lev_le_of_le ((List.pairwise_cons.mp (row_append (a:=z) row).1.2).1 _ hy)).trans bound) hit
    rw [eq] at no
    exact Outrun.cancel no win


#print axioms LowAnchor.order
#print axioms successor_order
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
