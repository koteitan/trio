import Inverse.WeakOrigin

/-! # The least possible last summand at a limit epsilon point -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

theorem Base.approach (s : Base P b) (hp : Fixed.Regular P)
    (hy : isOT y = true) (hl : y < psi z b z) :
    ∃ c, High c ∧ y < psi z c z ∧ psi z c z < psi z b z := by
  let A : trio.State := ⟨P,s.tree.data.1,s.tree.data.2.1⟩
  have hv : evaluate A.1 = psi z b z := s.tree.eval
  have ht : Certified A.1 := by unfold Certified;rw [hv];exact s.tree
  have hu (n : Nat) : Certified (trio.step A n).1 := (ht.child hp.atomic.1 n).1
  obtain ⟨n,hn⟩ := BMRank.covers (BMRank.of_tree ht) hp.atomic.1
    (fun n => BMRank.of_tree (hu n)) hy (hv.symm ▸ hl)
  let k := n+2
  have hj : BMRank.rank (trio.step A n) < BMRank.rank (trio.step A (k+1)) := by
    apply lt_of_le_of_lt (BMRank.le (expansion_reach A (by omega : n ≤ k)))
    have hlen := hp.length
    have hg := (Snoc.larger_child (B := A) hp.atomic hlen
      (hp.free _ (by omega : P.length-1 < P.length)) k).2
    have hg' := hp.child (Tower.inv s.tree) (by omega : 2 ≤ k)
    exact BMRank.lt (Snoc.strict_prefix (A := trio.step A k) (B := trio.step A (k+1)) hg'.atomic.1
      (expansion_prefix P (Nat.le_succ k)) hg)
  have hi := hp.child (Tower.inv s.tree) (by omega : 2 ≤ k+1)
  obtain ⟨c,sc⟩ := base hi.atomic hi.free (hu (k+1))
  have hs : evaluate (trio.step A (k+1)).1 = psi z c z := sc.tree.eval
  refine ⟨c,sc.large,?_,?_⟩
  · rw [← hs]
    apply lt_of_le_of_lt hn
    have h1 := BMRank.of_tree (A := trio.step A n) (hu n)
    have h2 := BMRank.of_tree (A := trio.step A (k+1)) (hu (k+1))
    rw [h1.2,h2.2] at hj
    exact (BMRank.value_lt h1.1 h2.1).mp hj
  rw [← hs]
  exact (s.tree.child hp.atomic.1 (k+1)).2

theorem Base.no_end (s : Base P b) (hp : Fixed.Regular P) (p : T) : b ≠ endArg p := by
  intro e
  subst b
  have ho := Logarithm.cut_ot s.tree.data.2.2.ot
  obtain ⟨c,hc,hl,hu⟩ := s.approach hp ho
    (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by decide : Om one ≠ z)⟩))
  have h1 := ((psi_lt_psi_z_iff.mp hl).resolve_left (lt_irrefl _)).2
  have h2 := ((psi_lt_psi_z_iff.mp hu).resolve_left (lt_irrefl _)).2
  obtain ⟨t,rfl,ht,_⟩ := between_app (x := z) (by rwa [app_z_right] : app p z < c) h2.le
  have ht' := (app_lt_app_left_iff _).mp h2
  cases t with
  | z => exact lt_irrefl _ ht
  | psi a y c =>
    have hh : Om one ≤ psi a y z := hc _ (by rw [summands_app];exact List.mem_append_right _ List.mem_cons_self)
    exact hh.not_gt ((head_le_self _).trans_lt ht')

theorem add_end (x : T) : ∃ v, add x (Om one) = endArg v := by
  induction x with
  | z => exact ⟨z,rfl⟩
  | psi a b c _ _ ih =>
    rw [Om,add_psi_psi]
    split
    · exact ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := ih
    exact ⟨psi a b v,congrArg (psi a b) hv⟩

theorem Base.raw_no_end (s : Base P b) (hp : Fixed.Regular P) (p : T) :
    Snoc.arg P ≠ endArg p := by
  intro he
  obtain ⟨v,hv⟩ := add_end (spArg z z p)
  apply s.no_end hp v
  rw [← s.normal,he,endArg,spArg_app,Om,spArg_cons,spArg,step,if_neg (fun h => not_lt_z _ h.1)]
  exact hv

theorem stronger (h : Form x) (hh : High x) (hn : ∀ p, x ≠ endArg p) :
    ∀ q ∈ summands x, Low.part one ≤ q := by
  induction x with
  | z => simp [summands]
  | psi a y c _ _ ih =>
    have hc := (Limit.high_psi.mp hh).2
    have hf := (cons_iff.mp h).2.2.1
    have hi := ih hf hc (fun p e => hn (psi a y p) (congrArg (psi a y) e))
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · cases c with
      | z =>
        have ha := (Limit.high_psi.mp hh).1
        have ha' : one ≤ a := le_of_not_gt (fun he => ha (lt_one_iff.mp he))
        rcases ha'.eq_or_lt with rfl|hl
        · exact le_of_not_gt fun e => hn z (by
            have hy := ((psi_lt_psi_z_iff.mp e).resolve_left (lt_irrefl _)).2
            rw [lt_one_iff.mp hy];rfl)
        exact (psi_lt_psi_z_iff.mpr (.inl hl)).le
      | psi d u t => exact (hi _ List.mem_cons_self).trans (cons_iff.mp h).2.2.2.1
    exact hi _ hq

theorem Base.strong (s : Base P b) (hp : Fixed.Regular P) :
    Low.Large P one ∧ ∀ q ∈ summands b, Low.part one ≤ q :=
  ⟨stronger (raw_form _) s.high (s.raw_no_end hp),
    stronger (.of_ot (isOT_arg s.tree.data.2.2.ot)) s.large (s.no_end hp)⟩

#print axioms Base.strong
end Ytosk.Inverse.Weak
