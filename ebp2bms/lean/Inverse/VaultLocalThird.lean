import Inverse.VaultLocalSource

/-! # A row-two test confined to the copy root and its prefix -/
namespace Ytosk.Inverse.ThirdRow
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Local
open ALbE LB
variable (h : Case M r L)
include h

def limitArg : T → Bool
  | z => false
  | psi _ b _ => !isSucc b

def test (M : Mat) (r k s : Nat) :=
  let ρ := valuation M
  let σ := valuation (expand M (s+k+3))
  Horizontal.good M ρ && limitArg (ρ.o r) &&
    (List.range (r+1)).all (fun i => isOT (σ.o i) && isOT (σ.v i)) &&
    decide (fsD (ρ.o r) (natT (k+1)) ≤ σ.o r) && decide (σ.o r ≤ ρ.o r)

theorem band {s : Nat} (ha : Atomic M) (ht : test M r k s = true) :
    Vault.Sweep.Band M (k+1) (s+k+3) := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨hm,hy⟩,hv⟩,hb⟩,hu⟩ := ht
  have hg := Horizontal.good_of hm
  have hn : 2 ≤ s+k+3 := by omega
  let σ := valuation (expand M (s+k+3))
  have hs := h.standard_step (s+k+3)
  have hl := (recut h hn).size
  have ht' (i) (hi : i ≤ r) : Single (σ.o i) ∧ isOT (σ.v i) = true :=
    ⟨⟨(hv i (by omega)).1,o_psi_form (consistent hs.1 hs.2) (hi.trans_lt hl)⟩,(hv i (by omega)).2⟩
  obtain ⟨b,he,hz⟩ := argument h
  obtain ⟨a',b',he'⟩ := (ht' r le_rfl).1.2
  have hy' : isSucc b = false := by simpa [he,limitArg] using hy
  have hne : ∀ s, (valuation M).o r ≠ psi s z z :=
    fun _ hh => hz (psi.inj (he.symm.trans hh)).2.1
  have hro : RO (natT (k+1)) ((valuation M).o r) (σ.o r) :=
    ⟨_,_,_,_,he,he',hg.ot_o _ (source h).size,(ht' _ le_rfl).1.1,hy',hne z,
      hb,hu,.inl (by simp [natT])⟩
  have hr := propagate (source h) ha hg (before h hn) (fun i hi => ht' i hi.le) hro hne
  have he₀ := h.len
  have hx : M.length-1=r+L := by omega
  have hz' : col M (M.length-1) ≠ (0,0,0) := by
    rw [hx]
    intro hh
    have := h.heights.2
    rw [e2_of_col hh] at this
    contradiction
  have hpath := Horizontal.Local.path h.std ha hg hz'
  obtain ⟨a,b,hp⟩ := hpath.mpr (by simp [lastTy,hx,h.heights.2])
  refine ⟨by omega,?_,hp.cof_omega,?_⟩
  · rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact hr.single.1.1
  rw [hp.fs_eq_fsD,Weak.atomic_root ha h.std.1 h.std.2,
    Weak.atomic_root (h.atomic ha (by omega)) hs.1 hs.2]
  exact ⟨ro_lb hr,hr.le⟩

#print axioms band
end Local
end Ytosk.Inverse.ThirdRow

