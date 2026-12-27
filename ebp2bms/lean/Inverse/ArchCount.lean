import Inverse.GroveCopies

/-! # Repeated triples followed by repeated pairs -/
namespace Ytosk.Inverse.Arch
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
open Grove.Peak (top)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

structure Count where
  triples : Nat
  pairs : Nat

def inc (m : Count) : Count := ⟨m.triples,m.pairs+1⟩
def start (h : Nat) : Count := ⟨h,0⟩
def amount (m : Count) := app (mulT threshold m.triples) (mulT ridge m.pairs)
def carry (m : Count) (x : T) := app (amount m) x
def peak (m : Count) (r : Nat) := carry m (prior r)
def chain (d r : Nat) (m : Count) := many (top r d) m.triples ++ March.chain d r m.pairs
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

theorem amount_start (h : Nat) : amount (start h) = mulT threshold h :=
  app_z_right _

theorem chain_end (d r : Nat) (m : Count) :
    chain d r (inc m) = chain d r m ++ Port.core d r := by
  simp only [chain,inc,March.chain_end,List.append_assoc]

theorem triples_root (h : Nat) : isOT (psi z (mulT threshold h) z) = true := by
  refine isOT_psi_iff.mpr ⟨rfl,isOT_mulT (by decide) ⟨_,_,rfl⟩ _,rfl,z_le _,?_⟩
  induction h with
  | zero => simp [mulT,comps]
  | succ h ih =>
    intro q hq
    rw [mulT,comps_app] at hq
    rcases List.mem_append.mp hq with hq|hq
    · exact (comps_lt (show isOT (psi z threshold z) = true by decide) _ hq).trans_le (le_app_self _ _)
    apply (ih _ hq).trans_le
    rw [mulT_succ'];exact le_app_self _ _

theorem prefix_root (ho : isOT (psi z a z) = true) (hx : isOT (psi z x z) = true)
    (ha : ∀ q ∈ summands a, head x ≤ q) : isOT (psi z (app a x) z) = true := by
  have ht := isOT_app_of (isOT_arg ho) (isOT_arg hx) ha
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt ho _ hq).trans_le (le_app_self _ _)
  apply (comps_lt hx _ hq).trans_le
  rw [← add_eq_app ht]
  exact add_le_add_right _ (isOT_arg ho) (isOT_arg hx) (z_le _)

theorem mult_root (m : Count) : isOT (psi z (amount m) z) = true := by
  apply prefix_root (triples_root _) (March.mult_root _)
  intro q hq
  rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq]
  cases m.pairs with
  | zero => exact z_le _
  | succ n => exact (show ridge ≤ threshold by decide)

theorem mult_ot (m : Count) : isOT (amount m) = true := isOT_arg (mult_root _)

theorem amount_mem (hq : x ∈ summands (amount m)) : ridge ≤ x := by
  rw [amount,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];decide
  rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact le_rfl

theorem carry_root (hx : isOT (psi z x z) = true) (hl : head x ≤ ridge) (m : Count) :
    isOT (psi z (carry m x) z) = true :=
  prefix_root (mult_root _) hx (fun _ hq => hl.trans (amount_mem hq))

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
end Ytosk.Inverse.Arch
