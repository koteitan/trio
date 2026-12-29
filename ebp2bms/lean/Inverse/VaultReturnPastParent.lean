import Inverse.VaultReturnPastGrand

/-! # The parent of a changing bottom-one descendant has the same index on both sides -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem PastNode.positive (hs : standard M)
    (f : StableFrame M x b a r u m) (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) : entry M 1 (x+l) ≠ 0 ∧ entry M 1 (a+l) ≠ 0 := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have pr : entry M 1 (a+l) ≠ 0 := by
    intro zero
    have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
    rw [(consistent hs.1 hs.2 _ (by omega : a+l < M.length)).2,vRhs,if_pos zero] at gain
    exact T.not_lt_z _ gain
  refine ⟨?_,pr⟩
  intro zero
  have e := f.gap.same.middle pt.old
  rw [if_neg (unguarded (by omega : x < x+l) (by omega : entry M 1 (x+l) ≤ entry M 1 x) (.refl _))] at e
  omega

theorem PastNode.parent (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l) (ne : m ≠ l)
    (pos : entry M 1 (x+l) ≠ 0) (top : entry M 2 (x+l) = 1) :
    ∃ t, par M 1 (x+l) = some (x+t) ∧ par M 1 (a+l) = some (a+t) ∧
      (valuation (M.take b)).v (x+t) = (valuation M).v (a+t) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨e,hp⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
  have lt := par_lt _ _ _ _ hp
  have sub := anc0_of_par _ _ _ _ hp
  have pc := p1r_child X J sub lt hp (by omega) (fun j p eq => pt.nb j
    (by rw [par_take _ _ _ (by omega)];exact p)
    (by rw [col_take _ (by omega),bump_take _ (by have := par_lt _ _ _ _ p;omega),eq]))
  have path := anc0_par pt.path (by omega) pc
  have := path.le
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  have child := mem_children_iff.mpr ⟨(by omega : x+l < M.length),pc⟩
  have cp := f.gap.same.child_inside hs f.gap.size.le pt.old child
  have inc := par1_entry_lt hp
  have same : HeartMatch M x (x+(a-x)) r u := by rw [show x+(a-x)=a by omega];exact f.gap.same
  have up := same.rise_child f.len.le (by omega : x ≤ x+t) lt (by omega)
    (by rw [par_take _ _ _ (by omega)];exact pc)
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];exact inc)
  rw [show x+t+(a-x)=a+t by omega,show x+l+(a-x)=a+l by omega] at up
  have peer := par1_of_child (mem_children_iff.mp cp).2 up
  refine ⟨t,hp,peer,?_⟩
  have nb : TNB (M.take (x+u)) (x+t) := by
    intro j p eq
    have bad : entry (M.take (x+u)) 2 (x+t) = 1 := e2_of_col eq
    rw [entry_take M 2 (by omega)] at bad
    exact par1_e2_ne_one X.loc.2.1 hp bad
  have bx := (bound _ path (by omega) nb).2
  rw [show x+t+(a-x)=a+t by omega] at bx
  have root := read_prefix hs hv (by omega : x+l < x+u) lt (by omega)
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← read_prefix hs hv (by omega : x+l < b) lt f.size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))] at root
  rw [← read_prefix hs hv (by omega : a+l < a+u) (par_lt _ _ _ _ peer) f.gap.size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact peer))]
  exact (root.symm.trans_le bx.le).antisymm bx.upper


#print axioms PastNode.parent
#print axioms PastNode.positive
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
