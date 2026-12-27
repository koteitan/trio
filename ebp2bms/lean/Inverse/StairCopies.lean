import Inverse.RidgePath

/-! # All one-step expansions of a finite staircase -/
namespace Ytosk.Inverse.Levels
open T Forest Graft Groups
open Stack (Roots)
open Principal (standard)
variable {k m n r d : Nat} {P M : Mat} {b : T}

def towerAt (k n : Nat) := (node (k+1))^[n] z
def plate (k n : Nat) := copies [(k+2,k+2,0)] 1 n

theorem node_cof (h : r ≤ k) : cof (node r (Om (natT (k+3)))) = .omega := by
  have hh : ¬ lt (idx (k+1)) (idx r) = true :=
    (Strip.mono.monotone (by omega : r+1 ≤ k+2)).not_gt
  have hb : cof (Om (natT (k+3))) = .big (idx (k+1)) := big_idx _
  rw [node,cof,if_neg (by simp [Om]),if_neg (by
    simp [isSucc,last,Om,one,show natT (k+3) ≠ z from idx_ne (k+2)]),hb]
  simp [hh]

theorem node_fs (h : r ≤ k) (n : Nat) :
    fs (node r (Om (natT (k+3)))) (natT n) = node r (towerAt k n) := by
  have hh : ¬ lt (idx (k+1)) (idx r) = true :=
    (Strip.mono.monotone (by omega : r+1 ≤ k+2)).not_gt
  have hb : cof (Om (natT (k+3))) = .big (idx (k+1)) := big_idx _
  have he (u : T) : fs (Om (natT (k+3))) u = u := fs_idx (k+2) u
  have hg (j : Nat) : gam (idx (k+1)) (Om (natT (k+3))) j = towerAt k j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [gam,ih,he,towerAt,towerAt,Function.iterate_succ_apply']; rfl
  rw [node,fs_psi_diag (by simp [Om]) hb hh,hg,he]; rfl

theorem tower_ot (h : r ≤ k) (n : Nat) : isOT (node r (towerAt k n)) = true := by
  rw [← node_fs h]
  exact (fs_ot_lt (node_ot _ _) ⟨isOT_natT n,by rw [node_cof h]; exact ⟨n,rfl⟩⟩).1

theorem erase_tower (h : r < k) (n : Nat) :
    sf (node r (node (r+1) (towerAt k (n+1)))) = node r (towerAt k (n+1)) := by
  apply erase (by omega) _ _ (tower_ot h _)
  · rw [towerAt,Function.iterate_succ_apply']; exact z_lt_psi _ _ _
  rw [towerAt,Function.iterate_succ_apply',node,cut,cut,if_neg (fun he => ?_)]
  have hl : idx (r+2) ≤ idx (k+1) := Strip.mono.monotone (by omega : r+3 ≤ k+2)
  rcases psi_lt_psi.mp he.2 with hh|⟨_,hh⟩|⟨_,_,hh⟩
  · exact hl.not_gt hh
  · exact not_lt_z _ hh
  exact lt_irrefl _ hh

theorem plate_word (k n : Nat) : Word (k+2) (plate k n) (towerAt k n) := by
  have h : Span (k+1) (k+2) [(k+2,k+2,0)] (k+3) (node (k+1)) := .start .nil
  simpa [plate,show k+3-(k+2) = 1 by omega,towerAt] using h.iterate n

theorem plate_read (h : r ≤ k) (n : Nat) :
    Records (r+1) (flight r (k-r+1) ++ plate k (n+1)) (node r (towerAt k (n+1))) := by
  generalize he : k-r = a
  induction a using Nat.strong_induction_on generalizing r with
  | h a ih =>
    rw [flight_succ,List.cons_append]
    rcases h.eq_or_lt with rfl|h
    · rw [show a = 0 by omega]; exact record ((plate_word r (n+1)).single r) (tower_ot le_rfl _)
    have hh := ih (k-(r+1)) (by omega) h rfl
    rw [show k-(r+1)+1 = a by omega] at hh
    exact hh.node (erase_tower h _) (tower_ot h.le _)

theorem stairs_succ (n : Nat) : stairs (n+1) = stairs n ++ [(n+1,n+1,0)] := by
  simp [stairs,List.range_succ,Nat.add_comm]

theorem stair_expand (P : Mat) (k n : Nat) :
    expand (P ++ stairs (k+3)) n = P ++ stairs (k+1) ++ plate k n := by
  let B := P ++ stairs (k+1)
  let C : Mat := [(k+2,k+2,0)]
  let N := B ++ C ++ [(k+3,k+3,0)]
  have h : Span (k+1) (k+2) C (k+3) (node (k+1)) := .start .nil
  have hc : col N (B++C).length = (k+3,k+3,0) := Blocks.col_right _ [(k+3,k+3,0)] 0
  have hb : col N B.length = (k+2,k+2,0) := by
    rw [show N = B ++ [(k+2,k+2,0),(k+3,k+3,0)] by simp [N,C]]
    exact Blocks.col_right _ [(k+2,k+2,0),(k+3,k+3,0)] 0
  have hp : par N 0 (B++C).length = some B.length := by
    rw [par0_spec,e0_of_col hc,e0_of_col hb,List.length_append (as := B) (bs := C),show C.length = 1 from rfl]
    exact ⟨by omega,by omega,by intro j hj hj'; omega⟩
  have hq : par N 1 (B++C).length = some B.length := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col hb,e1_of_col hc]; exact decide_eq_true (Nat.lt_succ_self _))]
  rw [stairs_succ (k+2),stairs_succ (k+1),← List.append_assoc,← List.append_assoc]
  simpa only [show k+3-(k+2) = 1 by omega] using expand_span h B hq n


def stairTerm (b : T) (k : Nat) := Low.val b (Om (natT (k+3)))

theorem stair_cof (b : T) (k : Nat) : cof (stairTerm b k) = .omega :=
  Low.val_cof _ _ (node_cof (Nat.zero_le k))

theorem stair_fs (b : T) (k n : Nat) :
    fs (stairTerm b k) (natT n) = Low.val b (towerAt k n) := by
  have hh : fs (Low.part (Om (natT (k+3)))) (natT n) = Low.part (towerAt k n) :=
    node_fs (Nat.zero_le k) n
  rw [stairTerm,Low.val_fs _ _ (node_cof (Nat.zero_le k)),hh]; rfl

theorem tower_lt (k n : Nat) : towerAt k n < towerAt k (n+1) := by
  induction n with
  | zero => exact z_lt_psi _ _ _
  | succ n ih =>
    unfold towerAt at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (n := n+1)]
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,ih⟩))

theorem stair_mono (b : T) (k : Nat) : StrictMono fun n => fs (stairTerm b k) (natT n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  dsimp only
  rw [stair_fs,stair_fs]; exact Low.val_lt _ (tower_lt _ _)

variable (h : Gaps.High P)
include h

theorem plate_roots (k n : Nat) :
    Snoc.arg (expand (P ++ stairs (k+3)) (n+1)) = app (Snoc.arg P) (Low.part (towerAt k (n+1))) ∧
    Roots (expand (P ++ stairs (k+3)) (n+1)) (Low.val (Snoc.arg P) (towerAt k (n+1))) := by
  have hs := stairs_std h (k+3)
  have hh : standard (expand (P ++ stairs (k+3)) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have ht : isOT (stairTerm (Snoc.arg P) k) = true := stairs_ot h (k+1)
  have ho := (fs_ot_lt ht ⟨isOT_natT (n+1),by rw [stair_cof];exact ⟨_,rfl⟩⟩).1
  rw [stair_fs] at ho
  rw [stair_expand,List.append_assoc] at hh ⊢
  have hw := plate_read (Nat.zero_le k) n
  rw [Nat.sub_zero] at hw
  exact hw.roots h.base.seed rfl (by simp [flight]) hh ho

theorem stair_exact (k n : Nat) :
    evaluate (expand (P ++ stairs (k+3)) (n+1)) =
      fs (evaluate (P ++ stairs (k+3))) (natT (n+1)) := by
  have hs := stairs_std h (k+3)
  have ht : evaluate (P ++ stairs (k+3)) = stairTerm (Snoc.arg P) k := stairs_value h (k+1)
  rw [ht,stair_fs]
  exact (plate_roots h k n).2.value (.exp _ hs.1) (expand_ne_SRO hs.1 _)

theorem stair_desc (k n : Nat) :
    evaluate (expand (P ++ stairs (k+3)) n) < evaluate (P ++ stairs (k+3)) := by
  have ht : evaluate (P ++ stairs (k+3)) = stairTerm (Snoc.arg P) k := stairs_value h (k+1)
  cases n with
  | zero =>
    rw [stair_expand,show plate k 0 = [] from rfl,List.append_nil]
    have hx := Ridge.exact_step h (k+1)
    rw [Ridge.value h,show Ridge.limit P = Levels.next P from rfl,stairs_eq] at hx
    rw [hx]
    cases k with
    | zero =>
      have hs : standard (diag P) := stairs_std h 1
      rw [show P ++ stairs (0+1) = diag P from rfl,(advance h.base.seed hs.1 hs.2).tree.eval,
        Ridge.limit_fs]
      exact Low.val_lt _ (z_lt_psi _ _ _)
    | succ k =>
      rw [stairs_value h k,← Ridge.limit_fs]
      exact Ridge.increasing _ (by omega : k+2 < k+1+1+2)
  | succ n =>
    rw [stair_exact h,ht]
    exact (fs_ot_lt (show isOT (stairTerm (Snoc.arg P) k) = true from stairs_ot h (k+1))
      ⟨isOT_natT _,by rw [stair_cof]; exact ⟨_,rfl⟩⟩).2

theorem stair_bounds (k : Nat) : Remaining.At (P ++ stairs (k+3)) := by
  have ht : evaluate (P ++ stairs (k+3)) = stairTerm (Snoc.arg P) k := stairs_value h (k+1)
  refine ⟨by rw [ht]; exact stairs_ot h (k+1),?_⟩
  intro n
  refine ⟨n+2,le_rfl,?_,stair_desc h _ _⟩
  rw [stair_exact h,ht]
  exact (stair_mono _ _ (by omega : n < n+2)).le

#print axioms stair_exact
#print axioms stair_desc
#print axioms stair_bounds
end Ytosk.Inverse.Levels
