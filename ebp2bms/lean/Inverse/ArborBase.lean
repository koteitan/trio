import Inverse.CanopyBridge

/-! # A certified list of nonempty payloads followed by bare pairs

The Arbor modules generalize the Arch proof. The prefix in Count now carries
a list of matrices and their certified values, in place of a repetition count.
Only the final unfilled pairs are counted. The two families agree on Canopy.ones.
-/

namespace Ytosk.Inverse.Arbor
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

structure Count where
  blocks : Canopy.Series
  pairs : Nat

def inc (m : Count) : Count := ⟨m.blocks,m.pairs+1⟩
def start (h : Canopy.Series) : Count := ⟨h,0⟩
def amount (m : Count) := app (Canopy.total m.blocks.1) (mulT ridge m.pairs)
def carry (m : Count) (x : T) := app (amount m) x
def peak (m : Count) (r : Nat) := carry m (prior r)
def chain (d r : Nat) (m : Count) := Canopy.entries d r m.blocks.1 ++ March.chain d r m.pairs
def train (d r : Nat) (m : Count) (S : Cargo) := chain d r m ++ row d r S
def cost (m : Count) (S : Cargo) := carry m (weight S)
def allowed (m : Count) (S : Cargo) : Prop := m.pairs = 0 ∨ S ≠ []
variable {m : Count}
theorem split (hn : m.pairs ≠ 0) : ∃ k, m = inc k := by
  obtain ⟨h,n⟩ := m
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => exact ⟨⟨h,n⟩,rfl⟩

theorem amount_inc (m : Count) : amount (inc m) = app (amount m) ridge := by
  rw [amount,inc,amount];simp only [mulT_succ',app_assoc]

theorem amount_start (h : Canopy.Series) : amount (start h) = Canopy.total h.1 :=
  app_z_right _

theorem chain_end (d r : Nat) (m : Count) :
    chain d r (inc m) = chain d r m ++ Port.core d r := by
  simp only [chain,inc,March.chain_end,List.append_assoc]

theorem mult_root (m : Count) : isOT (psi z (amount m) z) = true := by
  apply Arch.prefix_root m.blocks.2.root (March.mult_root _)
  intro q hq
  have h := m.blocks.2.mem hq
  cases m.pairs with
  | zero => exact z_le _
  | succ n => exact (show ridge ≤ threshold by decide).trans h

theorem mult_ot (m : Count) : isOT (amount m) = true := isOT_arg (mult_root _)

theorem amount_mem (hq : x ∈ summands (amount m)) : ridge ≤ x := by
  rw [amount,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (show ridge ≤ threshold by decide).trans (m.blocks.2.mem hq)
  rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact le_rfl

theorem carry_root (hx : isOT (psi z x z) = true) (hl : head x ≤ ridge) (m : Count) :
    isOT (psi z (carry m x) z) = true :=
  Arch.prefix_root (mult_root _) hx (fun _ hq => hl.trans (amount_mem hq))

theorem prior_ot (m : Count) (r : Nat) : isOT (psi z (peak m r) z) = true :=
  carry_root (Ramp.prior_root _) (March.prior_lt _).le _

theorem peak_ot (m : Count) (r : Nat) : isOT (peak m r) = true := isOT_arg (prior_ot _ _)
theorem peak_node (m : Count) (r s : Nat) : isOT (node r (peak m s)) = true :=
  to_node (prior_ot _ _) _

theorem ge_right (ho : isOT (app x y) = true) : y ≤ app x y := by
  rw [← add_eq_app ho]
  exact add_le_add_right _ (isOT_app_left ho) (isOT_app_right ho) (z_le _)

theorem mass (m : Count) (r : Nat) : Mass (peak m r) := by
  refine ⟨peak_ot _ _,(Ramp.prior_mass r).ge.trans (ge_right (peak_ot m r)),?_⟩
  intro q hq
  rw [peak,carry,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (Mountain.upper_ge _).trans (amount_mem hq)
  exact (Ramp.prior_mass _).mem _ hq

theorem peak_mono (k : Count) : StrictMono (peak k) := fun _ _ hh =>
  (app_lt_app_left_iff _).mpr (Nested.upper_mono (psi_lt_psi_z_iff.mpr (.inl (Strip.mono
    (show _+1 < _+1 from Nat.succ_lt_succ hh)))))

theorem ordered (k : Count) (j r s : Nat) : isOT (app (peak k j) (node r (peak k s))) = true :=
  isOT_app_of (peak_ot _ _) (peak_node _ _ _) (fun _ hq =>
    (Normal.small_node _ _).le.trans ((mass _ _).mem _ hq))

theorem mult_mass (m : Count) : Mass (amount (inc m)) := by
  refine ⟨mult_ot _,?_,?_⟩
  · rw [amount_inc];exact (Mountain.upper_ge _).trans (ge_right (amount_inc m ▸ mult_ot (inc m)))
  intro q hq
  exact (Mountain.upper_ge _).trans (amount_mem hq)

theorem dropped (s : Nat) (m : Count) (x : T) (hh : Mass x) (ho : isOT (app (amount (inc m)) x) = true) :
    Close (idx s) (app (amount (inc m)) x) (amount (inc m)) := by
  have hx := mult_mass m
  have hu : Mass (app (amount (inc m)) x) := by
    refine ⟨ho,hx.ge.trans (le_app_self _ _),?_⟩
    intro q hq
    rw [summands_app] at hq
    exact (List.mem_append.mp hq).elim (hx.mem _) (hh.mem _)
  refine .inr ⟨⟨(app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr
    ((z_le _).lt_of_ne hh.ne.symm)),?_⟩,mass_high hu _,mass_high hx _⟩
  intro u c _ _ q hq
  exact .inl (comps_lt (mult_root _) _ (comps_mono (z_le _) hq)).le

open Deep (spike_fs spike_cof)
theorem peak_fs (m : Count) (s : Nat) (x : T) : fs (peak m (s+1)) x = carry m (upper x) := by
  rw [peak,carry,fs_app _ (by simp [prior,upper])]
  exact congrArg _ (spike_fs s x)

theorem peak_cof (m : Count) (s : Nat) : cof (peak m (s+1)) = .big (natT (s+1)) := by
  rw [peak,carry,cof_app _ (by simp [prior,upper])]
  exact spike_cof _

#print axioms peak_node
end Ytosk.Inverse.Arbor

/-! # Bounds on arguments under omega after both kinds of block -/
namespace Ytosk.Inverse.Arbor
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Nested (upper_mono)
open Deep (one_le)
variable {m : Count}

theorem chain_shift (d e r : Nat) (m : Count) : shift d e (chain d r m) = chain e r m := by
  rw [chain,chain,show shift d e (_ ++ _) = _ from List.map_append .., ← shift, ← shift, Fan.chain_shift]
  rw [Canopy.entries_shift]

theorem chain_lift (d e r : Nat) (m : Count) :
    liftBy e (chain d r m) = chain (d+e) r m := by
  rw [chain,chain,← Fan.chain_lift]
  rw [← Canopy.entries_lift d r e m.blocks.1]
  simp [lift_shift,TRIO.shiftr01]

def bound (m : Count)(r : Nat) := node r (peak m (r+1))

theorem bound_lt (m : Count)(r : Nat) : bound m r < Om (idx (r+1)) :=
  psi_lt_om_iff.mpr (Strip.mono (by omega : r+1 < r+2))

theorem bound_mono (m : Count) : StrictMono (bound m) := fun _ _ h =>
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

def Safe (m : Count)(s : Nat) (x : T) := ∀ q ∈ comps (idx s) x, q < carry m (upper x)

theorem safe_child (hy : y < peak m (s+1)) (ho : isOT (node s y) = true) :
    Safe m s (node s y) := by
  have hx : y < carry m (upper (node s y)) := by
    have hp : amount m < carry m (upper (node s y)) :=
      (app_z_right _).symm.trans_lt ((app_lt_app_left_iff _).mpr (z_lt_psi _ _ _))
    rcases le_or_gt y (amount m) with hl|hl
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

theorem cost_more (m : Count) (S : Cargo) (M : Mat) (x : T) :
    cost m (S++[(M,x)]) = app (cost m S) (upper x) := by
  rw [cost,cost,Mountain.weight_snoc,carry,carry,app_assoc]

theorem cost_app (m : Count) (S U : Cargo) :
    cost m (S++U) = app (cost m S) (weight U) := by
  rw [cost,cost,Mountain.weight_app,carry,carry,app_assoc]

theorem cost_nil (m : Count) : cost m [] = amount m := app_z_right _

theorem cost_mem {q : T} (hq : q ∈ summands (cost m S)) : Lift.W ≤ q := by
  rw [cost,carry,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (Mountain.upper_ge _).trans (amount_mem hq)
  exact weight_mem hq

structure Packet (m : Count)(r : Nat) (S : Cargo) : Prop where
  ot : isOT (cost m S) = true
  fleet : ∀ d, Fleet d r S
  small : ∀ p ∈ S, p.2 < bound m r
  closed : ∀ p ∈ S, Safe m r p.2
  first : m.pairs = 0 ∨ Port.First S

theorem Packet.node (h : Packet m r S) : isOT (Levels.node r (cost m S)) = true := by
  refine isOT_psi_iff.mpr ⟨isOT_natT _,h.ot,rfl,z_le _,?_⟩
  intro q hq
  rw [cost,carry,comps_app,List.mem_append] at hq
  rcases hq with hq|hq
  · exact (comps_lt (to_node (mult_root m) r) _ hq).trans_le (le_app_self _ _)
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
        exact add_le_add_right _ (mult_ot _) (isOT_app_right (isOT_app_left ho)) (z_le _)
      exact hc _ List.mem_cons_self _ hh
    have ht : weight S ≤ app (upper x) (weight S) :=
      (rest_lt (show isOT (psi wT x (weight S)) = true from isOT_app_right ho)).le
    have ho' : isOT (cost m S) = true := by
      apply isOT_app_of (mult_ot _) (isOT_app_right (isOT_app_right ho))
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

def face (d r : Nat)(m : Count)(n : Nat) := chain d (r+1) (inc m) ++ (d,r+2,1)::row d (r+1) (bare n)
def snow (m : Count)(n : Nat) := cost (inc m) (bare n)
theorem snow_eq (m : Count)(n : Nat) : snow m n = carry m (Ramp.snow n) := by
  rw [snow,cost,carry,amount_inc,app_assoc,Ramp.snow_eq];rfl

theorem snow_root (m : Count)(n : Nat) : isOT (psi z (snow m n) z) = true := by
  rw [snow_eq]
  exact carry_root (Ramp.snow_root n rfl) le_rfl m

theorem snow_ot (m : Count)(n : Nat) : isOT (snow m n) = true := isOT_arg (snow_root _ _)
theorem snow_node (r : Nat)(m : Count)(n : Nat) : isOT (node r (snow m n)) = true := to_node (snow_root _ _) _

theorem train_shift (d e r : Nat)(m : Count) (S : Cargo) : shift d e (train d r m S) = train e r m S := by
  rw [train,train,show shift d e (_ ++ _) = _ from List.map_append ..]
  exact congrArg₂ (· ++ ·) (chain_shift ..) (shift_row ..)

theorem train_lift (d e r : Nat)(m : Count) (S : Cargo) :
    liftBy e (train d r m S) = train (d+e) r m S := by
  rw [train,train,← chain_lift,← row_lift]
  simp [lift_shift,TRIO.shiftr01]

theorem face_train (d r : Nat)(m : Count)(n : Nat) : face d r m n = train d (r+1) (inc m) (bare (n+1)) := by
  rw [face,train,Mountain.bare_row,Mountain.bare_row];rfl

#print axioms safe_child
#print axioms Packet.node
end Ytosk.Inverse.Arbor

/-! # Reading a mixed prefix by the original column equations -/
namespace Ytosk.Inverse.Arbor
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Grove.Peak (pair)
open March (Front Read)
open Deep (Place Slice Values Open floor)
open Mountain (Clear bare)
open Woods (list)
variable {m : Count} {ts : List T}

theorem train_floor (h : Layout d L) (r : Nat) (m : Count) (S : Cargo) :
    Floor d (train d r m S ++ L) := by
  rw [train,chain,List.append_assoc,List.append_assoc]
  apply Canopy.floor_app (Canopy.entries_floor _ _ m.blocks.2.pos)
  intro i;simpa only [Fan.train,List.append_assoc] using Fan.train_floor h r m.pairs S (i:=i)

theorem prepend (ht : Front d r M ts) (u : Canopy.Series) :
    Front d r (Canopy.entries (d+1) r u.1 ++ M) (summands (Canopy.total u.1) ++ ts) :=
  Canopy.prepend u.2.pos (isOT_arg u.2.root) ht

theorem read_peak (h : Reading (d+1) L a)
    (ho : isOT (app (peak m r) a) = true) :
    Read d r (chain (d+1) r (inc m) ++ L) (app (peak m r) a) := by
  rw [chain,List.append_assoc]
  refine ⟨_,prepend (March.run h r m.pairs) m.blocks,?_⟩
  have he := Mountain.total ho
  rw [peak,carry,amount,app_assoc,app_assoc,summands_app] at he
  rw [peak,carry,amount,app_assoc,app_assoc,March.carry,app_assoc];exact he

open Canopy (Positive total entries piece fruit)
theorem with_row (hs : Positive S) (hn : S ≠ []) (ho : isOT (total S) = true)
    (hL : Reading (d+1) L a) (hU : Fleet (d+2) r U) (hu : isOT (weight U) = true) :
    Front d (r+1) (entries (d+1) (r+1) S ++ row (d+1) (r+1) U ++ L)
      (summands (app (total S) (app (weight U) a))) := by
  induction S using List.reverseRecOn with
  | nil => contradiction
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    obtain ⟨ht,hm⟩ := hs _ (List.mem_append_right _ List.mem_cons_self)
    rw [Canopy.add] at ho
    have hv : Front d (r+1) (piece (d+1) (r+1) M ++ (row (d+1) (r+1) U ++ L))
        (fruit x::summands (app (weight U) a)) := by
      apply Canopy.prefix_front ht hm (isOT_app_right ho) (Mountain.row_floor hL.shape _ _) (Port.row_start hL.shape _ _)
      intro D N i p ρ hw hp he hg hc hsi hf hv
      apply Deep.row_read hL hU hu hw hp he hg _ hsi hf hv
      intro k hk
      exact (hc k hk).imp_right fun hu he => by rw [hu] at he;contradiction
    rw [Canopy.snoc,List.append_assoc,List.append_assoc,Canopy.add,app_assoc,summands_app]
    exact Canopy.prepend hs.left (isOT_app_left ho) hv

theorem read_mark (h : Reading (d+1) L a) (hs : Packet m r S) (hn : allowed m S)
    (ho : isOT (app (cost m S) a) = true) (hne : m.blocks.1 ≠ [] ∨ m.pairs ≠ 0) :
    Read d (r+1) (train (d+1) (r+1) m S ++ L) (app (cost m S) a) := by
  rw [train,chain,List.append_assoc,List.append_assoc]
  have he := Mountain.total ho
  rw [cost,carry,amount,app_assoc,app_assoc,summands_app] at he
  rw [cost,carry,amount,app_assoc,app_assoc]
  have hw := isOT_app_right hs.ot
  by_cases hm : m.pairs = 0
  · have ht := with_row m.blocks.2.pos (hne.resolve_right (not_not.mpr hm))
      (isOT_arg m.blocks.2.root) h (hs.fleet _) hw
    rw [hm]
    rw [hm] at he
    rw [List.append_assoc] at ht
    refine ⟨_,ht,?_⟩
    rw [summands_app]
    exact he
  have ht := (Fan.row_front h (hs.fleet _) hw (hn.resolve_left hm)
    (hs.first.resolve_left hm)).extend m.pairs
  refine ⟨_,prepend ht m.blocks,?_⟩
  rw [summands_app (mulT ridge _),summands_mulT_eq (x:=ridge) ⟨_,_,rfl⟩] at he
  exact he

theorem read_face (h : Reading (d+1) L a)
    (ho : isOT (app (snow m n) a) = true) :
    Read d (r+1) (face (d+1) r m n ++ L) (app (snow m n) a) := by
  rw [face,chain_end,List.append_assoc,List.append_assoc,← List.append_assoc (Port.core _ _),
    chain,List.append_assoc]
  refine ⟨_,prepend ((March.flagged h (r+1) n).extend m.pairs) m.blocks,?_⟩
  rw [snow,cost,carry,app_assoc] at ho ⊢
  have he : sumN (summands (amount m) ++ [ridge,z]) = amount (inc m) := by
    rw [show [ridge,z] = [ridge] ++ [z] by rfl,← List.append_assoc,
      show [ridge] = summands ridge from rfl,← summands_app,← amount_inc]
    rw [sumN,List.foldl_append]
    change sf (add (sumN (summands (amount (inc m)))) z) = _
    rw [Mountain.total (mult_ot _),add_z_right,sf_ot (mult_ot _)]
  have ht := Graft.fold (l := summands (amount m) ++ [ridge,z]) (t := app (weight (bare n)) a)
    (by rw [he];exact ho)
  rw [he,amount,summands_app (Canopy.total _),summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩] at ht
  simp only [List.append_assoc] at ht
  exact ht

#print axioms read_face
#print axioms read_mark
end Ytosk.Inverse.Arbor

/-! # Copies at the rising finite indices -/
namespace Ytosk.Inverse.Arbor
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Mountain (Copies printCol Above above_append above_tag row_floor copy_row)
open Groups (Sound)
variable {p : Nat} {m : Count}

theorem chain_floor (d r : Nat) (m : Count) : Floor d (chain d r m) := by
  have h : Layout d [] := ⟨by simp,by simp⟩
  intro i;simpa [train,row] using train_floor h r m [] (i:=i)

theorem copy_chain (he : N = A ++ chain (d+1) r m ++ R)
    (hc : col N p = (d,r,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (chain (d+1) r m) (chain (d+j+1) (r+j) m) := by
  unfold chain at he ⊢
  rw [← List.append_assoc A] at he
  have ha := he
  rw [List.append_assoc (A ++ _)] at ha
  have h₁ := Canopy.copy_entries ha m.blocks.2.pos hc hp j
  have h₂ := March.copy_chain he hc (above_append ha hp (Canopy.entries_floor _ _ m.blocks.2.pos)) j
  rw [List.length_append] at h₂
  exact h₁.join h₂

section
variable {L : Cargo}
def unit (d r : Nat) (k : Count) (L : Cargo) := [(d,r,0)] ++ chain (d+1) r k ++ row (d+1) r L

def rises (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :=
  (List.range n).flatMap fun j => unit (d+j) (r+j) k L

theorem rises_next (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = unit d r k L ++ rises (d+1) (r+1) k L n := by
  simp [rises,List.range_succ_eq_map,List.flatMap_map,Nat.add_left_comm,Nat.add_comm]

theorem rises_end (d r : Nat) (k : Count) (L : Cargo) (n : Nat) :
    rises d r k L (n+1) = rises d r k L n ++ unit (d+n) (r+n) k L := by
  simp [rises,List.range_succ]

theorem expand_with (A : Mat) (d r : Nat) (k : Count) (n : Nat)
    (copy : ∀ {N A R : Mat} {p : Nat}, N = A ++ row (d+1) r L ++ R →
      col N p = (d,r,0) → Above N p A.length (d+1) → ∀ j,
      Copies N p A.length j (row (d+1) r L) (row (d+1+j) (r+j) L)) :
    expand (A ++ unit d r k L ++ [(d+1,r+1,1)]) n = A ++ rises d r k L n := by
  let B := unit d r k L
  let M := A ++ B
  let N := M ++ [(d+1,r+1,1)]
  have hl : M.length = A.length+B.length := List.length_append
  have hm : A.length < M.length := by rw [hl];simp [B,unit]
  have hn : N.length = M.length+1 := by simp [N]
  have he : N.length-1 = M.length := by omega
  have hd : col N A.length = (d,r,0) := by
    rw [← col_take _ hm,show N.take M.length = M from List.take_left]
    exact Blocks.col_right A B 0
  have hc : col N M.length = (d+1,r+1,1) := Blocks.col_right M [(d+1,r+1,1)] 0

  let F := A++[(d,r,0)]
  let G := F++chain (d+1) r k
  have hw : N = G ++ row (d+1) r L ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unit,G,F]
  have hp : N = F ++ chain (d+1) r k ++ (row (d+1) r L ++ [(d+1,r+1,1)]) := by
    rw [hw,List.append_assoc]
  have ha : Above N A.length F.length (d+1) := by
    simp [F,Above];intro l h h';omega
  have hb : Above N A.length G.length (d+1) := above_append hp ha (chain_floor _ _ _)
  have hf : Floor (d+1) (row (d+1) r L) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r L (i := i))
  have hx := above_append hw hb (fun hi => hf hi)
  rw [show (G ++ row (d+1) r L) = M by simp [M,B,unit,G,F]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hpar : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unit (d+j) (r+j) k L := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]

    have h2 := copy_chain hp hd ha j
    have h3 := copy hw hd hb j
    simp only [G,F,List.length_append,show d+1+j = d+j+1 by omega] at h2 h3
    have hg : Copies N A.length A.length j B (unit (d+j) (r+j) k L) := by
      apply Copies.join (h1.join h2)
      rw [List.length_append,← Nat.add_assoc];exact h3
    apply List.ext_getElem (by simp [hg.1])
    intro u hu hu'
    have hh := hg.2 u (by simpa using hu)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hu'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unit (d+j) (r+j) k L)[u] = printCol N A.length (A.length+u) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+u)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hpar,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,rises,hl]

theorem expand_bare (A : Mat) (d r : Nat) (k : Count) (n : Nat) (hs : Sound L) :
    expand (A ++ unit d r k L ++ [(d+1,r+1,1)]) n = A ++ rises d r k L n :=
  expand_with A d r k n (fun he => copy_row he hs)

#print axioms expand_bare
end
end Ytosk.Inverse.Arbor
