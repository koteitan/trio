import Inverse.VaultReturnLowTail

/-! # A row can catch up only through an old grandchild whose value increases -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def GrandGain (M : Mat) (x b a u m : Nat) :=
  ∃ c ∈ children (M.take (x+u)) (x+m), ∃ k ∈ children (M.take (x+u)) c,
    (valuation (M.take (x+u))).o k < (valuation M).o (k+(a-x)) ∧
    (valuation (M.take b)).o k ≤ (valuation M).o (k+(a-x))

open BumpAt
namespace LowFrame
variable (f : LowFrame M p n rk x b a r u m)
include f

theorem row_order (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hc : c ∈ children (M.take (x+u)) (x+m)) (none : ¬ GrandGain M x b a u m) :
    let F := term (M.take b) c
    let G := term M (c+(a-x))
    G ≤ F ∧ (F ≤ G → ¬ Anc0 M c (x+u) ∧
      ∀ k ∈ children (M.take (x+u)) c,
        (valuation M).o (k+(a-x)) = (valuation (M.take (a+u))).o (k+(a-x))) := by
  have := f.len
  have := f.size
  have cl := (mem_children hc).2
  have cm := (mem_children hc).1
  rw [List.length_take] at cl
  let A := children (M.take (x+u)) c
  let F := (valuation (M.take b)).o
  let G := (valuation M).o ∘ (· + (a-x))
  obtain ⟨L,left,lateL⟩ := RowCut.kids (M.take b) c (x+u)
  rw [List.take_take,min_eq_left f.len.le] at left
  obtain ⟨R,right,late⟩ := RowCut.kids M (c+(a-x)) (a+u)
  rw [f.row hc] at right
  have l : rowAt (M.take b) c = A.map F ++ L.map F := by rw [rowAt,left,List.map_append]
  have r : rowAt M (c+(a-x)) = A.map G ++ R.map (valuation M).o := by
    rw [rowAt,right,List.map_append,List.map_map]
  have st := Sibling.take (i:=b) H.std
  have leftRow : ∀ e ∈ rowAt (M.take b) c, Single e := List.forall_mem_map.mpr
    (fun _ he => single_o (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children he).2)
  have rightRow := f.rank.row H hv h hh (f.under H.std hv hc).2
  have lo := isOT_sumN _ (fun _ he => (leftRow _ he).1)
  have ro := isOT_sumN _ (fun _ he => (rightRow.1 _ he).1)
  rw [l] at leftRow
  rw [r] at rightRow
  have old (k) (hk : k ∈ A) : k < x+u := by
    have := (mem_children hk).2
    rw [List.length_take] at this
    omega
  have cmp (k) (hk : k ∈ A) : G k ≤ F k :=
    le_of_not_gt fun lt => none ⟨_,hc,k,hk,(prior_le H.std hv (old k hk) f.len.le f.size).trans_lt lt,lt.le⟩
  have rev (le : term (M.take b) c ≤ term M (c+(a-x))) :
      sumN (A.map F ++ L.map F) ≤ sumN (A.map G ++ R.map (valuation M).o) := by
    rw [← l,← r]
    exact le_of_not_gt fun lt => le.not_gt (omega_lt_omega ro lo lt)
  have still (le : term (M.take b) c ≤ term M (c+(a-x))) :
      ¬ Anc0 M c (x+u) ∧ ∀ k ∈ A,
        (valuation M).o (k+(a-x)) = (valuation (M.take (a+u))).o (k+(a-x)) := by
    have agree := RowCut.agree leftRow rightRow cmp (rev le)
    have eq (k) (hk : k ∈ A) : G k = (valuation (M.take (x+u))).o k := by
      refine le_antisymm (le_of_not_gt (fun lt => none ⟨_,hc,_,hk,lt,(agree _ hk).ge⟩)) ?_
      exact (prior_le H.std hv (old k hk) f.len.le f.size).trans_eq (agree _ hk).symm
    refine ⟨?_,fun k hk => (eq _ hk).trans (f.unshifted H.std hv hc hk).1.symm⟩
    intro path
    obtain ⟨k,hk,ha⟩ := child_toward path (by omega) (by omega)
    rcases ha.le.lt_or_eq with lt|e
    · have mem : k ∈ A := by
        unfold A;rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true lt⟩
      exact (strict_range H.std hv lt f.len f.size ha).ne ((eq k mem).symm.trans (agree k mem))
    subst k
    have mem : x+u ∈ children (M.take b) c := by
      rw [children_take,List.mem_filter];exact ⟨hk,decide_eq_true f.len⟩
    have last : ∃ S, L = (x+u)::S := by
      rw [left] at mem
      have hx := (List.mem_append.mp mem).resolve_left (fun he => (lt_irrefl _ (old _ he)))
      obtain ⟨D,S,e⟩ := List.append_of_mem hx
      have ord := children_sorted (M.take b) c
      rw [left,e] at ord
      have nil : D = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro z hz
        have lt := (List.pairwise_append.mp (List.pairwise_append.mp ord).2.1).2.2
          z hz _ List.mem_cons_self
        exact lt.not_ge (lateL _ (by rw [e];exact List.mem_append_left _ hz)))
      exact ⟨_,by rw [e,nil,List.nil_append]⟩
    obtain ⟨S,rfl⟩ := last
    rw [List.map_cons] at leftRow
    apply (rev le).not_gt
    apply RowCut.extra leftRow rightRow cmp
    intro e he
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp he
    exact f.tail H hv h hh hc hk (by rw [right];exact List.mem_append_right _ hk') (late _ hk')
  refine ⟨le_of_not_gt (fun gt => ?_),still⟩
  have nil : R = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro k hk
    have mem : k ∈ children M (c+(a-x)) := by rw [right];exact List.mem_append_right _ hk
    exact (still gt.le).1 (f.pull (by omega) (by omega)
      (anc_between (anc0_of_child mem) _ (by have := f.before;omega) (late k hk))))
  apply gt.not_ge
  apply omega_le_omegaO ro lo
  rw [nil,List.map_nil,List.append_nil] at rightRow r
  rw [r,l]
  exact RowCut.extend leftRow rightRow cmp
end LowFrame


#print axioms LowFrame.row_order
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
