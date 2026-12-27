import Inverse.FanCell

/-! # Bounds for the payload after a common initial sum -/
namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Nested (upper_mono)
open Deep (one_le)

def bound (m r : Nat) := node r (peak m (r+1))

theorem bound_lt (m r : Nat) : bound m r < Om (idx (r+1)) :=
  psi_lt_om_iff.mpr (Strip.mono (by omega : r+1 < r+2))

theorem bound_mono (m : Nat) : StrictMono (bound m) := fun _ _ h =>
  psi_lt_psi_z_iff.mpr (.inl (Strip.mono (Nat.succ_lt_succ h)))

theorem below_bound (ho : isOT (node k (carry m (upper (node k v)))) = true) :
    node k v < bound m k := by
  have hl : v < carry m (upper (node k v)) := by
    apply comps_lt ho
    rw [carry,comps_app]
    apply List.mem_append_right
    rw [upper,comps,if_neg (show ¬ lt wT (idx k) = true from (idx_lt k).asymm)]
    simp [node,comps,show lt (idx k) (idx k) = false from Bool.eq_false_iff.mpr (lt_irrefl' _)]
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl.trans
    ((app_lt_app_left_iff _).mpr (upper_mono (Normal.leaf_lt _ _)))⟩)

def Safe (m s : Nat) (x : T) := ∀ q ∈ comps (idx s) x, q < carry m (upper x)

theorem safe_child (hy : y < peak m (s+1)) (ho : isOT (node s y) = true) :
    Safe m s (node s y) := by
  have hx : y < carry m (upper (node s y)) := by
    have hp : mulT ridge m < carry m (upper (node s y)) :=
      (app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))
    rcases le_or_gt y (mulT ridge m) with hl|hl
    · exact hl.trans_lt hp
    obtain ⟨u,he,_,_⟩ := between_app ((app_z_right _).trans_lt hl) hy.le
    have hu : u < prior (s+1) := (app_lt_app_left_iff _).mp (he.symm.trans_lt hy)
    refine he.trans_lt ((app_lt_app_left_iff _).mpr ?_)
    cases u with
    | z => exact z_lt_psi _ _ _
    | psi i t v =>
      rcases psi_lt_psi_z_iff.mp hu with hm|⟨rfl,ht⟩
      · exact psi_lt_psi_z_iff.mpr (.inl hm)
      refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)
      by_contra! hg
      cases t with
      | z => exact hg.not_gt (z_lt_psi _ _ _)
      | psi j a c =>
        have hj : j = idx s := by
          have hl : j < idx (s+1) := (lt_om_iff.mp ht).resolve_left (by simp)
          have hh : idx s ≤ j := le_of_not_gt (fun h => hg.not_gt (psi_lt_psi_z_iff.mpr (.inl h)))
          rw [Normal.idx_succ] at hl
          exact hh.eq_or_lt.resolve_right (fun h => hl.not_ge (succ_le_of_lt h)) |>.symm
        subst j
        have hh : a < y := by
          apply comps_lt ho
          rw [he,comps_app]
          apply List.mem_append_right
          rw [comps,if_neg (show ¬ lt wT (idx s) = true from (idx_lt s).asymm)]
          simp [comps,show lt (idx s) (idx s) = false from Bool.eq_false_iff.mpr (lt_irrefl' _)]
        exact hg.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩))
  intro q hq
  rw [node,comps,if_neg (show ¬ lt (idx s) (idx s) = true from lt_irrefl' _)] at hq
  simp only [comps,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|hq|hq
  · exact hx
  · exact (comps_lt ho _ hq).trans hx
  rw [comps_natT _ _ (comps_mono (z_le _) hq)]
  exact (z_le _).trans_lt hx

theorem Safe.ground (ht : Tree M x) : Safe m s x := by
  unfold Safe
  rw [comps_nil_of_lt_Om ht.data.2.2.ot ((val_lt_Om1 (Tower.val ht)).trans_le (le_psi_sub (one_le s)))]
  simp

theorem Safe.add (hx : Safe m s x) (hy : Safe m s y) (ho : isOT (app x y) = true) : Safe m s (app x y) := by
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (hx _ hq).trans_le (app_le_app_left _ (upper_mono.monotone (le_app_self _ _)))
  refine (hy _ hq).trans_le (app_le_app_left _ (upper_mono.monotone ?_))
  by_cases hn : x = z
  · rw [hn];exact le_rfl
  exact (lt_app_right ho hn).le

theorem pieces_lt (hl : app x y < bound m s) (ho : isOT (app x y) = true) :
    x < bound m s ∧ y < bound m s := by
  refine ⟨(le_app_self _ _).trans_lt hl,?_⟩
  by_cases hn : x = z
  · subst x;exact hl
  exact (lt_app_right ho hn).trans hl

theorem bound_le (h : node r y < bound m s) : r ≤ s := by
  have ht := psi_lt_om_iff.mp (h.trans (bound_lt m s))
  by_contra! he
  exact ht.not_ge (Strip.mono.monotone (by omega : s+2 ≤ r+1))


theorem to_node (h : isOT (psi z x z) = true) (r : Nat) : isOT (node r x) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,isOT_arg h,rfl,z_le _,fun _ hq =>
    comps_lt h _ (comps_mono (z_le _) hq)⟩

theorem cost_more (m : Nat) (S : Cargo) (M : Mat) (x : T) :
    cost m (S++[(M,x)]) = app (cost m S) (upper x) := by
  rw [cost,cost,Mountain.weight_snoc,carry,carry,app_assoc]

theorem cost_app (m : Nat) (S U : Cargo) :
    cost m (S++U) = app (cost m S) (weight U) := by
  rw [cost,cost,Mountain.weight_app,carry,carry,app_assoc]

theorem cost_nil (m : Nat) : cost m [] = mulT ridge m := app_z_right _

theorem cost_mem {q : T} (hq : q ∈ summands (cost m S)) : Lift.W ≤ q := by
  rw [cost,carry,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact Mountain.upper_ge _
  exact weight_mem hq

structure Packet (m r : Nat) (S : Cargo) : Prop where
  ot : isOT (cost m S) = true
  fleet : ∀ d, Fleet d r S
  small : ∀ p ∈ S, p.2 < bound m r
  closed : ∀ p ∈ S, Safe m r p.2
  first : m = 0 ∨ Port.First S

theorem Packet.node (h : Packet m r S) : isOT (Levels.node r (cost m S)) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_natT _,h.ot,rfl,z_le _,?_⟩
  intro q hq
  rw [cost,carry,comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · exact (comps_lt (to_node (March.mult_root m) r) _ hq).trans_le (le_app_self _ _)
  have hs := h.small
  have hc := h.closed
  have ho := h.ot
  clear h
  induction S with
  | nil => contradiction
  | cons p S ih =>
    obtain ⟨M,x⟩ := p
    rw [weight,comps_app] at hq
    rw [cost,weight,carry] at ho
    have hu : carry m (upper x) ≤ cost m ((M,x)::S) := app_le_app_left _ (le_app_self _ _)
    rcases List.mem_append.mp hq with hh|hh
    · refine lt_of_lt_of_le ?_ hu
      rw [upper,comps,if_neg (show ¬ lt wT (idx r) = true from (idx_lt r).asymm),show comps (idx r) wT = [] from comps_nil_of_lt_Om (by decide) ((show wT < Om one by decide).trans_le (le_psi_sub (Strip.mono.monotone (by omega : 1 ≤ r+1))))] at hh
      simp [comps] at hh
      rcases hh with he|hh
      · change q = x at he
        subst q
        have hx : x < upper x := ((hs _ List.mem_cons_self).trans (bound_lt _ _)).trans
          ((Normal.small_node (r+1) z).trans_le (Mountain.upper_ge _))
        apply hx.trans_le
        rw [← app_assoc] at ho
        rw [carry,← add_eq_app (isOT_app_left ho)]
        exact add_le_add_right _ (March.mult_ot _) (isOT_app_right (isOT_app_left ho)) (z_le _)
      exact hc _ List.mem_cons_self _ hh
    have ht : weight S ≤ app (upper x) (weight S) :=
      (rest_lt (show isOT (psi wT x (weight S)) = true from isOT_app_right ho)).le
    have ho' : isOT (cost m S) = true := by
      apply isOT_app_of (March.mult_ot _) (isOT_app_right (isOT_app_right ho))
      intro u hu
      have hhd : head (weight S) ≤ upper x := (isOT_psi_iff.mp
        (show isOT (psi wT x (weight S)) = true from isOT_app_right ho)).2.2.2.1
      exact hhd.trans (summand_ge_of_app ho hu)
    exact (ih hh (fun p hp => hs p (List.mem_cons_of_mem _ hp))
      (fun p hp => hc p (List.mem_cons_of_mem _ hp)) ho').trans_le (app_le_app_left _ ht)

theorem Packet.raise (h : Packet m r S) (hs : r ≤ s) : Packet m s S := by
  refine ⟨h.ot,?_,?_,?_,h.first⟩
  · intro d p hp
    obtain ⟨hr,hb⟩ := h.fleet d p hp
    refine ⟨hr,fun i hi he => ?_⟩
    have hh := hb i hi he
    exact ⟨by omega,hh.2⟩
  · intro p hp
    exact (h.small p hp).trans_le ((bound_mono _).monotone hs)
  intro p hp q hq
  exact h.closed p hp q (comps_mono (Strip.mono.monotone (by omega : r+1 ≤ s+1)) hq)

open Mountain (bare)

def face (d r m n : Nat) := March.chain d (r+1) (m+1) ++ (d,r+2,1)::row d (r+1) (bare n)
def snow (m n : Nat) := cost (m+1) (bare n)
theorem snow_eq (m n : Nat) : snow m n = carry m (Ramp.snow n) := by
  rw [snow,cost,carry,mulT_succ',app_assoc,Ramp.snow_eq];rfl

theorem snow_root (m n : Nat) : isOT (psi z (snow m n) z) = true := by
  rw [snow_eq]
  exact March.carry_root (Ramp.snow_root n rfl) le_rfl m

theorem snow_ot (m n : Nat) : isOT (snow m n) = true := isOT_arg (snow_root _ _)
theorem snow_node (r m n : Nat) : isOT (node r (snow m n)) = true := to_node (snow_root _ _) _

theorem chain_shift (d e r m : Nat) : shift d e (March.chain d r m) = March.chain e r m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [March.chain,March.chain,show shift d e (Port.core d r ++ March.chain d r m) =
        shift d e (Port.core d r) ++ shift d e (March.chain d r m) from List.map_append ..,ih]
    simp [shift,Port.core,Nat.add_comm 1 e]

theorem chain_lift (d e r m : Nat) :
    liftBy e (March.chain d r m) = March.chain (d+e) r m := by
  induction m with
  | zero => exact lift_nil _
  | succ m ih =>
    rw [March.chain,March.chain,show liftBy e (Port.core d r ++ March.chain d r m) =
        liftBy e (Port.core d r) ++ liftBy e (March.chain d r m) by simp [lift_shift,TRIO.shiftr01],ih]
    simp [lift_shift,TRIO.shiftr01,Port.core,Nat.add_right_comm]

theorem train_shift (d e r m : Nat) (S : Cargo) : shift d e (train d r m S) = train e r m S := by
  rw [train,train,show shift d e (_ ++ _) = _ from List.map_append ..]
  exact congrArg₂ (· ++ ·) (chain_shift ..) (shift_row ..)

theorem train_lift (d e r m : Nat) (S : Cargo) :
    liftBy e (train d r m S) = train (d+e) r m S := by
  rw [train,train,← chain_lift,← row_lift]
  simp [lift_shift,TRIO.shiftr01]

theorem face_train (d r m n : Nat) : face d r m n = train d (r+1) (m+1) (bare (n+1)) := by
  rw [face,train,Mountain.bare_row,Mountain.bare_row];rfl

#print axioms safe_child
#print axioms Packet.node
end Ytosk.Inverse.Fan
