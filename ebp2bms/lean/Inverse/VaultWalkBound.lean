import Inverse.VaultWalkTop

/-! # Preserve the index bound even when normalization removes the index -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

def LimitAt (ρ : Valn) (i : Nat) (A : List Nat) (j : Nat) (y : T) :=
  step (ρ.v i) (t2B (ρ.v i) ρ A) (ρ.v j) y z

def Bound (ρ : Valn) (i : Nat) (A : List Nat) (j : Nat) :=
  ∀ y, ρ.o j = psi (ρ.v j) y z → ρ.v i < ρ.v j →
    (∀ x ∈ comps (ρ.v i) y, x ≤ LimitAt ρ i A j y) ∧
    (∀ x ∈ comps (ρ.v i) (ρ.v j), x ≤ LimitAt ρ i A j y)

def Holds (M : Mat) (ρ : Valn) (i : Nat) :=
  ((CL M i).map ρ.o).Pairwise (fun a b => b ≤ a) ∧
    ∀ A j C, CL M i = A ++ j::C → Bound ρ i A j

def Valid (M : Mat) := Sound M ∧ ∀ i, Holds M (valuation M) i

theorem parent (h : Ready M ρ rk i) (he : Holds M ρ i) : Parent M ρ i := by
  refine ⟨?_,he.1⟩
  intro A j C hh s y ho hs
  have hj : j ∈ CL M i := by simp [hh]
  obtain ⟨w,hw⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hj)).2
  rw [sf_ot (h.child hj).2.1] at hw
  obtain rfl := (psi.inj (ho.symm.trans hw)).1
  have hb := he.2 A j C hh y ho hs
  exact ⟨hb.1,fun _ => hb.2⟩

theorem one_le {B : T} (hc : isOT (psi s y z) = true) :
    one ≤ step a B s y z :=
  one_le_of_ne_z (lt_of_le_of_lt (z_le _) (lt_step hc z)).ne'

theorem last_bound (h : Ready M ρ rk i) (hp : p ∈ CL M i) (hl : p+1 = M.length)
    (A : List Nat) : Bound ρ i A p := by
  intro y he hs
  obtain ⟨ho,hv⟩ := h.leaf hp hl
  obtain rfl := (psi.inj (he.symm.trans ho)).2.1
  refine ⟨by simp [comps],?_⟩
  intro x hx
  apply le_trans _ (one_le (isOT_psi_zz (h.child hp).2.1))
  rw [hv] at hx
  split at hx
  · contradiction
  rcases comps_add _ _ _ _ hx with hx|hx
  · rw [comps_nil_of_le (h.parent_ot hp) (h.ancestor
      (mem_children_iff.mp (cl_mem_children hp)).2)] at hx;contradiction
  exact small hx


open AT0
variable (H : Data M p) (h : Ready M (valuation M) rk i)
include H h


theorem advance (hh : Earlier M (valuation M) rk i) {A C : List Nat} (he : CL M i = A ++ j::C)
    (hj : j ∈ CL (M.take p) i) (ho : Valid (M.take p))
    (hm : (valuation M).o j = psi ((valuation M).v j) y z) (hv : (valuation (M.take p)).v j = (valuation M).v j)
    (hs : (valuation M).v i < (valuation M).v j) :
    (∀ x ∈ comps ((valuation M).v i) ((valuation M).v j), x ≤ LimitAt (valuation M) i A j y) ∧
    (∀ w, (valuation (M.take p)).o j = psi ((valuation M).v j) w z →
      ∀ x ∈ comps ((valuation M).v i) w, x ≤ LimitAt (valuation M) i A j y) := by
  obtain ⟨ha,_,R,hr⟩ := same H he hj
  have hjm : j ∈ CL M i := by simp [he]
  have hjt := (mem_children (cl_mem_children hj)).2
  have ht := Sibling.take (i:=p) H.std
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hjm).2
  have hl := (h.rank _ h.size).2.1 j (cl_mem_children hjm) hc.1 hc.2
  have hg := (grow H h hh (by rwa [lenT H.len] at hjt : j < p)).1 hl
  obtain ⟨t,ht'⟩ := o_psi_sub (consistent ht.1 ht.2) hjt
  rw [sf_ot (H.pre.ot_v _ hjt)] at ht'
  have hb := (ho.2 i).2 A j R hr t ht' (by rwa [ha,hv])
  have hs' : LimitAt (valuation (M.take p)) i A j t ≤ LimitAt (valuation M) i A j y :=
    move H he hj (h.child hjm).2.2 hg ht' hm
  rw [ha,hv] at hb
  refine ⟨fun x hx => (hb.2 x hx).trans hs',?_⟩
  intro w hw
  obtain rfl := (psi.inj (ht'.symm.trans hw)).2.1
  exact fun x hx => (hb.1 x hx).trans hs'

#print axioms advance
end Walk
end Ytosk.Inverse.Extension
