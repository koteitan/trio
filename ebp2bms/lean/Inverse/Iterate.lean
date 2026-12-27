import Inverse.Outline

/-! # The counter in the copies is a multiple of omega raised to the branch sum -/
namespace Ytosk.Inverse.Layers
open T Groups Markers
variable {L : List (Mat × T)} {r k m j i : Nat}

def unit (L : List (Mat × T)) := omega (arg L)
def base (L : List (Mat × T)) (j : Nat) := mulT (unit L) j
def high (L : List (Mat × T)) (k j : Nat) := tw (base L j) (k+1)
def out (L : List (Mat × T)) (k m j : Nat) := psi (base L j) (high L k m) z

variable (d : Placed r L)
include d

theorem single : Single (unit L) := d.arg_small.1.single

theorem base_ot (j : Nat) : isOT (base L j) = true :=
  isOT_mulT (single d).1 (single d).2 _

theorem mono : StrictMono (base L) := strictMono_nat_of_lt_succ (mulT_lt_succ (single d).2)

theorem base_pos (j : Nat) : one < base L (j+1) := by
  have hh : base L 1 = unit L := by simp [base,mulT]
  exact lt_of_lt_of_le (by rw [hh]; exact (d.arg_small.1.outer d.arg_small.2).pos)
    ((mono d).monotone (by omega : 1 ≤ j+1))

theorem base_lt (j : Nat) : base L j < Om one := by
  obtain ⟨b,hb⟩ := d.arg_small.1.shape
  unfold base unit
  rw [hb]
  cases j with
  | zero => exact z_lt_psi _ _ _
  | succ j => exact psi_lt_psi.mpr (.inl (by decide : z < one))

theorem add_base (j : Nat) : add (base L j) (unit L) = base L (j+1) := by
  have he := sumN_replicate (single d) (j+1)
  rw [List.replicate_succ',sumN_snoc,sumN_replicate (single d),
    sf_ot (isOT_add (isOT_mulT (single d).1 (single d).2 _) (single d).1)] at he
  exact he

theorem last_base (j : Nat) : last (base L (j+1)) = unit L := by
  obtain ⟨a,b,hb⟩ := (single d).2
  unfold base; rw [hb]
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem high_ot (k j : Nat) : isOT (high L k j) = true := tw_ot (base_ot d j) _

theorem next : Small r (app (arg L) one) := by
  have hh := d.arg_small.1.plus (Small.ones _)
  rw [add_one_eq_succ d.arg_small.1.ot] at hh
  exact hh

theorem base_fs (n : Nat) :
    fs (F r (omega (app (arg L) one))) (natT n) = F r (base L n) := by
  have hp : z < app (arg L) one := (z_le _).trans_lt (lt_succ_self _)
  obtain ⟨a,b,ha,hb⟩ := omega_succ_form d.arg_small.1.ot
  rw [Fixed.continuous ((next d).limit hp),hb,fs_succ_arg,base,unit,ha]

theorem base_valid (n : Nat) :
    isOT (F r (base L n)) = true ∧ F r (base L n) < F r (omega (app (arg L) one)) := by
  have hp : z < app (arg L) one := (z_le _).trans_lt (lt_succ_self _)
  have hh := ((next d).outer hp).outer
  have hc := (next d).limit hp
  have he : cof (F r (omega (app (arg L) one))) = .omega := by
    have ht := (Third.continuity hc (r+1)).1
    rw [F,cof,if_neg (by rw [tw]; simp)]
    split
    · rfl
    rw [ht]
  rw [← base_fs d n]
  exact fs_ot_lt hh ⟨isOT_natT n,by rw [he]; exact ⟨n,rfl⟩⟩

theorem out_ot (m j : Nat) : isOT (out L r m j) = true :=
  isOT_psi_iff.mpr ⟨base_ot d _,high_ot d _ _,rfl,z_le _,fun g hg =>
    comps_lt (base_valid d m).1 g (comps_mono (z_le _) hg)⟩

theorem high_gt (k j : Nat) : Om one < high L k (j+1) :=
  psi_lt_psi.mpr (.inl (tw_ge k (base_pos d j)))

theorem high_mono (k : Nat) : StrictMono (high L k) := fun _ _ h => tw_lt (mono d h) _

theorem high_fixed (k j : Nat) : omega (high L k (j+1)) = high L k (j+1) := by
  have he : ¬ high L k (j+1) < E0 :=
    ((by decide : E0 < Om one).trans (high_gt d _ _)).not_gt
  unfold high at *
  rw [tw,omega_big (high_ot d k (j+1)) he]; rfl

omit d in
theorem last_high (k j : Nat) : last (high L k j) = high L k j := rfl

theorem absorb (k j : Nat) : add (base L j) (high L k (j+1)) = high L k (j+1) := by
  cases j with
  | zero => rfl
  | succ j =>
    obtain ⟨b,hb⟩ := d.arg_small.1.shape
    have he : base L (j+1) = psi z b (base L j) := by
      change app (omega (arg L)) (base L j) = _
      rw [hb]; rfl
    rw [he,high,tw,add_psi_psi,if_pos (by exact
      (show psi z b z < Om one from psi_lt_psi.mpr (.inl (by decide : z < one))).trans (high_gt d k (j+1)))]

theorem cut_high (k : Nat) (hl : j < m) :
    cut (add (base L j) one) (high L k m) = high L k m := by
  have hh : base L j < tw (base L m) k := by
    cases k with
    | zero => exact mono d hl
    | succ k =>
      cases m with
      | zero => omega
      | succ m => exact (base_lt d _).trans (high_gt d _ _)
  have hn : ¬ high L k m < psi (add (base L j) one) z z := by
    intro he
    have ht : add (base L j) one ≤ tw (base L m) k := by
      rw [add_one_eq_succ (base_ot d j)]; exact Ytosk.succ_le_of_lt hh
    rcases lt_or_eq_of_le ht with h|h
    · exact (psi_lt_psi.mpr (.inl h)).not_gt he
    · rw [h] at he; exact (lt_irrefl _ he)
  rw [high,tw,cut,cut,if_neg (fun h => hn h.2)]

theorem normalize (hs : i ≤ j) (hl : j < m) {b : T} (hb : b < high L k m) :
    sp (base L i) b (out L k m j) = out L k m i := by
  have hh : psi (base L i) z z < out L k m j := by
    rcases hs.eq_or_lt with rfl|h
    · exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,z_lt_psi _ _ _⟩))
    exact psi_lt_psi.mpr (.inl (mono d h))
  rw [out,sp,if_pos ⟨hb,hh⟩]
  simp only [cut_high d k hl,sub]
  rw [if_neg (by exact lt_irrefl' _),add_z_right]; rfl

theorem compress (hs : i ≤ j) (hl : j < m) :
    sf (psi (base L i) (out L r m j) z) = out L r m i := by
  rw [sf,sf_ot (base_ot d i),sf_ot (out_ot d _ _),sf,add_z_right]
  exact normalize d hs hl (z_lt_psi _ _ _)

omit d in
theorem combine (d : Placed (k+1) L) (hl : j+1 < m) :
    sf (psi (base L j) (add (high L (k+1) (j+1)) (out L (k+1) m (j+1))) z) =
    out L (k+1) m j := by
  have hh : ¬ high L (k+1) (j+1) < out L (k+1) m (j+1) :=
    (psi_lt_psi.mpr (.inl ((base_lt d _).trans (high_gt d k j)))).not_gt
  rw [sf,sf_ot (base_ot d j),sf_ot (isOT_add (high_ot d _ _) (out_ot d _ _)),sf,add_z_right]
  change sp (base L j) z (add (psi (high L k (j+1)) z z) (psi _ _ z)) = _
  rw [add_psi_psi,if_neg (by exact hh),add_z_left,sp,if_neg (fun h => lt_irrefl' z h.1),add_z_left]
  exact normalize d (Nat.le_succ j) hl (high_mono d _ hl)



#print axioms combine
end Ytosk.Inverse.Layers
