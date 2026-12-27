import Inverse.VaultFlatSplit

/-! # Reading the frame above a horizontal repetition -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open Socket.Path (safe quiet spine)

def active (a b : T) : T → Bool
  | psi s y z =>
    decide (cof y = Cof.omega) && lt b y && lt (Om a) (psi s y z) &&
      lt b (fs y (natT 1)) && (decide ((split y (Om (succ s))).2 ≠ z) ||
        decide ((split (fs y (natT 1)) (Om (succ s))).2 = z))
  | _ => false

theorem active_ok (h : active a b c = true) (ho : isOT c = true) (hn : 1 ≤ n) :
    cof (spArg a b c) = .omega ∧ fs (spArg a b c) (natT n) = spArg a b (fs c (natT n)) := by
  unfold active at h
  split at h
  · simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hc,hb⟩,ha⟩,hf⟩,hh⟩ := h
    exact trig hc ho hb ha hf hh hn
  contradiction

/-- Normalization may expose a new fixed prefix on the first repetition. -/
def lead : T → T
  | z => z
  | psi _ y _ => init y

def repeats (a b c t : T) :=
  (match c with
   | psi _ y z => decide (y ≠ z) && isSucc y
   | _ => false) &&
    decide (t = psi a (app (lead t) c) z) &&
    decide (spArg a (spArg a z b) (fs c (natT 1)) = app (lead t) (fs c (natT 1)))

theorem repeats_ok (h : repeats a b c t = true) (ht : isOT t = true)
    (hc : cof c = .omega) (ho : isOT (app b c) = true) (hn : 1 ≤ n) :
    sf (psi a (app b (fs c (natT n))) z) = fs t (natT n) := by
  let p := lead t
  simp only [repeats,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,he⟩,hp⟩ := h
  change t = psi a (app p c) z at he
  change _ = app p _ at hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : fs c (natT (n+1)) = app (fs c (natT 1)) (fs c (natT n)) := by
    split at hs
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      simp only [fs,if_neg hs.1,if_pos hs.2,count_natT]
      simp [mulT]
    contradiction
  have hz : c ≠ z := by rintro rfl;contradiction
  have hh (v : T) : cof (app v c) = .omega := (cof_app v hz).trans hc
  have hv := (Normal.omega_ot ho (hh b) (n+1)).1
  rw [fs_app _ hz] at hv
  rw [he] at ht ⊢
  have hu := Normal.omega_psi a (hh p) (n+1)
  have hf := (Normal.omega_ot ht hu.1 (n+1)).1
  rw [hu.2,fs_app _ hz] at hf ⊢
  rw [sf,sf_ot (isOT_sub ht),sf_ot hv,sf,add_z_right,sp_eq_spArg,spArg_app,
    hm,spArg_app,hp,← sp_eq_spArg,← app_assoc]
  rw [hm,← app_assoc] at hf
  rw [sp_fold _ _ hf]

def frame (a b c t : T) :=
  decide (cof c = Cof.omega) && isOT (app b c) &&
  (decide (t = psi a (app (spArg a z b) c) z) ||
   (decide (t = psi a (spArg a (spArg a z b) c) z) && active a (spArg a z b) c) ||
   repeats a b c t)

theorem through (he : frame a b c t = true) (ht : isOT t = true) (n : Nat) (hi : 1 ≤ n) :
    isOT (app b (fs c (natT n))) = true ∧
    sf (psi a (app b (fs c (natT n))) z) = fs t (natT n) := by
  simp only [frame,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hc,ho⟩,he⟩ := he
  have hn : c ≠ z := by rintro rfl;contradiction
  have hh (v : T) : cof (app v c) = .omega := (cof_app v hn).trans hc
  have hv := (Normal.omega_ot ho (hh b) n).1
  rw [fs_app _ hn] at hv
  refine ⟨hv,?_⟩
  rcases he with he|he
  case inr => exact repeats_ok he ht hc ho hi
  have ha : isOT a = true := by rcases he with rfl|⟨rfl,_⟩ <;> exact isOT_sub ht
  rw [sf,sf_ot ha,sf_ot hv,sf,add_z_right,sp_eq_spArg,spArg_app]
  rcases he with rfl|⟨rfl,he⟩
  case inr =>
    have hh' := active_ok he (isOT_app_right ho) hi
    rw [(Normal.omega_psi a hh'.1 n).2,hh'.2]
  have hu := Normal.omega_psi a (hh (spArg a z b)) n
  have hf := (Normal.omega_ot ht hu.1 n).1
  rw [hu.2,fs_app _ hn] at hf ⊢
  rw [← sp_eq_spArg,sp_fold _ _ hf]

def check (M : Mat) (r : Nat) (π : Nat → Bool) (ρ : Valn) (i : Nat) :=
  if π i then
    match (children M i).reverse with
    | [] => false
    | j::K =>
      decide (j ≤ r) && π j && quiet π K.reverse && K.all (fun k => decide (k < r)) &&
      decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
      frame (ρ.v i) (sumN (K.reverse.map (cnt M ρ i))) (ρ.o j) (ρ.o i)
  else true

namespace Case
variable (h : Case M r L) (hn : 2 ≤ n)
include h

variable (ht : fixed M π = true) (hp : π (r+L) = true)
include ht hp hn

theorem read {K : List Nat} (hi : i < r) (he : Ytosk.children M i = K ++ [j])
    (hj : j ≤ r) (hq : quiet π K = true) (hl : ∀ k ∈ K, k < r)
    (hc : Counted M i j)
    (hmid : (valuation (M.take (r+L))).o r = omid M r L (valuation M))
    (hprev : j < r → (valuation (copies M r L n)).o j = fs ((valuation M).o j) (natT (index M r L n)))
    (hf : frame ((valuation M).v i) (sumN (K.map (cnt M (valuation M) i)))
      ((valuation M).o j) ((valuation M).o i) = true) :
    (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n)) := by
  have hs := h.standard_step n
  have hlen := h.len
  obtain ⟨harg,ho⟩ := through hf (h.good.ot_o i (by omega)) (index M r L n)
    (by unfold index; split <;> omega)
  rw [(consistent hs.1 hs.2 _ (h.inside hi)).1,oRhs,h.subscript hn ht hp hi,← ho]
  rcases hj.eq_or_lt with rfl|hj
  · have hpar := (mem_children_iff.mp (show j ∈ Ytosk.children M i by simp [he])).2
    rw [h.mid] at harg
    rw [h.children hn hpar he,List.map_append,h.left hn ht hp hi hq hl,
      h.mid,h.repeated hn hpar hc hmid harg]
  have hg : Ytosk.par M 0 r ≠ some i := by
    intro h'
    have hh : r ∈ Ytosk.children M i := mem_children_iff.mpr ⟨by omega,h'⟩
    rw [he,List.mem_append,List.mem_singleton] at hh
    exact hh.elim (fun he' => (lt_irrefl _ (hl r he'))) hj.ne'
  have hch : Ytosk.children (copies M r L n) i = Ytosk.children M i :=
    children_pre0 h.len h.pos h.par (by omega) hi hg
  have hh := (h.earlier hn hi hj).mpr hc
  rw [hch,he,List.map_append,h.left hn ht hp hi hq hl,List.map_singleton,sumN_snoc,
    cnt,if_neg hh.1,if_neg hh.2,hprev hj,add_eq_app harg,sf_ot harg]

#print axioms read
end Case
end Ytosk.Inverse.Horizontal

