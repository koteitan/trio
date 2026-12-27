import Inverse.VaultWide

/-! # Recovering an earlier standard matrix below a general diagonal -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
open Peel (lex at_zero move)
variable {A : Mat} {e : Nat}
theorem unique (h : A ++ liftBy e P = A ++ liftBy e Q) : P = Q := by
  rcases TRIO.seqlex_total P Q with he|hl|hl
  · exact he
  · have := (Woods.compare A e).mpr hl; rw [h] at this; exact (seqlex_irrefl _ this).elim
  · have := (Woods.compare A e).mpr hl; rw [h] at this; exact (seqlex_irrefl _ this).elim

theorem below (hd : D.1 = A ++ liftBy (e+1) M) (he : E.1 = A ++ liftBy (e+1) B.1) (hr : rank D ≤ rank E) :
    ∃ S : trio.State, S.1 = M ∧ rank S ≤ rank B := by
  induction B using WellFounded.induction bm4_wf generalizing E with
  | h B ih =>
    rcases hr.eq_or_lt with hh|hh
    · have hde := Common.injective hh
      exact ⟨B,unique (he.symm.trans (hde ▸ hd)),le_rfl⟩
    have hl := lex.mp hh
    rw [hd,he,Woods.compare] at hl
    have hn : B.1 ≠ [] := by intro h; rw [h] at hl; cases M <;> simp at hl
    have step (i : Nat) (hi : (trio.step E i).1 = A ++ liftBy (e+1) (trio.step B i).1)
        (hr' : rank D ≤ rank (trio.step E i)) : ∃ S : trio.State, S.1 = M ∧ rank S ≤ rank B := by
      have hn' : trio.Rel (trio.step B i) B := ⟨hn,i,rfl⟩
      obtain ⟨S,hs,hb⟩ := ih _ hn' hi hr'
      exact ⟨S,hs,hb.trans (BMRank.decrease hn').le⟩
    by_cases hz : col B.1 (B.1.length-1) = (0,0,0)
    · have hi : (trio.step E 1).1 = A ++ liftBy (e+1) (trio.step B 1).1 := by
        change expand E.1 1 = _
        rw [he,Woods.single _ _ hn]; rfl
      apply step 1 hi
      apply Criterion.lex_le
      rw [hi,hd,Woods.compare]
      exact at_zero hl hn hz
    have hn' : E.1 ≠ [] := by intro h; rw [BMRank.empty h] at hh; exact not_lt_of_ge zero_le hh
    rw [BMRank.eqn E hn',Ordinal.lt_iSup_iff] at hh
    obtain ⟨i,hi⟩ := hh
    refine step i ?_ (Order.lt_succ_iff.mp hi)
    change expand E.1 i = _
    rw [he,(Woods.move e A (move B hn hz) i).2]; rfl



structure Diag (A : Mat) (E : trio.State) (e : Nat) : Prop where
  eq : E.1 = A ++ [(e+1,1,0)]
  par : Ytosk.par E.1 1 A.length = some 0

namespace Diag
variable (h : Diag A E e)
include h

theorem zero : (trio.step E 0).1 = [] := by
  have hp := h.par
  rw [h.eq] at hp
  have hs : standard (A ++ [(e+1,1,0)]) := h.eq ▸ E.2
  change expand E.1 0 = _
  rw [h.eq];exact Pier.expand_cap (A:=A) (d:=e+1) hp hs 0

theorem step (i : Nat) :
    (trio.step E (i+1)).1 = A ++ liftBy (e+1) (trio.step E i).1 := by
  have hp := h.par
  rw [h.eq] at hp
  have hs : standard (A ++ [(e+1,1,0)]) := h.eq ▸ E.2
  change expand E.1 (i+1) = A ++ liftBy (e+1) (expand E.1 i)
  rw [h.eq];exact Pier.cap_step (A:=A) (d:=e+1) hp hs i

theorem earlier (hd : D.1 = A ++ liftBy (e+1) M) (hz : col M 0 = (0,0,0)) (hm : M ≠ []) :
    ∃ (S : trio.State) (n : Nat), S.1 = M ∧ rank S ≤ rank (trio.step E (n+1)) ∧
      rank (trio.step E (n+1)) < rank D := by
  have hu : rank D < rank E := by
    rw [lex,hd,h.eq,TRIO.seqlex_append_cancel]
    cases M with
    | nil => contradiction
    | cons a M =>
      change a = (0,0,0) at hz
      subst a
      rw [lift_shift,TRIO.shiftr01,List.map_cons]
      exact .inl (by simp [TRIO.collt])
  have hn : D.1 ≠ [] := List.length_pos_iff.mp (by rw [hd,List.length_append,lift_length]
                                                   have := List.length_pos_iff.mpr hm
                                                   omega)
  rw [BMRank.eqn E (by rw [h.eq];simp),Ordinal.lt_iSup_iff] at hu
  have hx : ∃ n, rank D ≤ rank (trio.step E (n+1)) := by
    obtain ⟨n,hh⟩ := hu
    exact ⟨n,(Order.lt_succ_iff.mp hh).trans (BMRank.le (expansion_reach E (Nat.le_succ n)))⟩
  classical
  have ht := Nat.find_spec hx
  have hr : rank (trio.step E (Nat.find hx)) < rank D := by
    generalize he : Nat.find hx = i
    cases i with
    | zero => rw [BMRank.empty h.zero];exact BMRank.pos hn
    | succ i => exact lt_of_not_ge (Nat.find_min hx (by omega : i < Nat.find hx))
  obtain ⟨S,hs,hb⟩ := below hd (h.step _) ht
  cases he : Nat.find hx with
  | zero =>
    rw [he,BMRank.empty h.zero] at hb
    exact ((BMRank.pos (show S.1 ≠ [] by rwa [hs])).not_ge hb).elim
  | succ n =>
    rw [he] at hb hr
    exact ⟨S,n,hs,hb,hr⟩
end Diag

#print axioms Diag.earlier
end Projection
end Ytosk.Inverse.Incline

