import Inverse.VaultReturnPastPull

/-! # A changed bottom-zero index strictly inside the match reads the next column -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem PastNode.forward (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (bot : entry M 2 (x+l) = 0)
    (old : l+1 < u) :
    upg M (a+l) = some (a+l+1) ∧ upg M (x+l) = some (x+l+1) ∧
      TNB (M.take (x+u)) (x+l+1) ∧ PastChange M rk x b a u (l+1) n false ∧
      rk false (a+l+1) < rk false (a+l) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have al := f.gap.size
  have pos := (pt.positive H.std f growth).2
  have zero : entry M 2 (a+l) = 0 := (e2_of_col (f.gap.same _ pt.old)).trans bot
  have gain : (valuation (M.take (a+u))).v (a+l) < (valuation M).v (a+l) := growth.gain
  have le : (valuation (M.take b)).v (x+l) ≤ (valuation M).v (a+l) := growth.le
  have len : a+l < M.length := by omega
  have forward : upg M (a+l) = some (a+l+1) := by
    cases jump : upg M (a+l) with
    | none => exact (gain.ne (plain H.std hv al.le (by omega) zero jump).symm).elim
    | some k =>
      have seen := (upg_take M (by omega : a+l+1 < a+u)).trans jump
      obtain ⟨_,_,_,_,eq|⟨_,lt⟩⟩ := upg_spec jump
      · exact congrArg some (by omega)
      rw [left_jump H.std hv al (by omega) jump,upgraded h len growth.small pos zero jump] at gain
      exact (gain.ne (read_prefix H.std hv (by omega : a+l < a+u) lt al.le (.inr seen))).elim
  obtain ⟨left,nb⟩ := f.pull_forward H.std old forward
  have small := ((h.rank _ len).2.2 pos).2.1 zero _ forward
  rw [upgraded h len growth.small pos zero forward,left_jump H.std hv al (by omega) forward] at gain
  rw [upgraded h len growth.small pos zero forward,left_jump H.std hv f.size (by omega) left] at le
  exact ⟨forward,left,nb,⟨small.trans growth.small,gain,le⟩,small⟩



theorem PastNode.outside (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (growth : PastChange M rk x b a u l n false) (bot : entry M 2 (x+l) = 0)
    (small : rk false (a+l) < rk true a) (old : l+1 < u) (off : ¬ Anc0 M (x+m) (x+l+1)) :
    ExitPoint M x (x+m) (x+l) ∧ upg M (x+l) = some (x+l+1) ∧
      IndexSlot M rk x b a u (l+1) := by
  have := pt.old
  have := f.len
  have := f.size
  have := f.before
  have := f.gap.size
  have := (mem_children f.left).1
  have := pt.path.le
  have al := f.gap.size
  obtain ⟨forward,left,_,next,rank⟩ := pt.forward H hv h f growth bot old
  have child := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega))
    (by omega) off
  have peer := (f.gap.same.child_iff H.std (by omega) al.le old).mp child
  have exit {i} (jump : upg M (i+l) = some (i+l+1)) (ch : i+l+1 ∈ children M i) :
      par M 1 (i+l) = some i := by
    obtain ⟨p,hp,hq,eq,_⟩ := upg_spec jump
    have pc := par0_of_upgshape hq (e0_of_col eq)
    rw [(mem_children_iff.mp ch).2] at pc
    cases pc
    exact hp
  have hp := exit forward peer
  have pair := (bound _ pt.path (by omega) pt.nb).2
  rw [show x+l+(a-x)=a+l by omega] at pair
  have low := pair.upper
  have sa := Sibling.take (i:=a+u) H.std
  have par' : par (M.take (a+u)) 1 (a+l) = some a := by rw [par_take M 1 _ (by omega),hp]
  have pos := guard_high sa (hv _ al).1.1 (le1_par1_up
    (le1_self (by rw [List.length_take];omega)) par' (by rw [List.length_take];omega))
    (par_lt _ _ _ _ par')
  have root := read_prefix H.std hv (by omega : a+l < a+u) (par_lt _ _ _ _ hp) al.le (.inl par')
  rw [root] at pos
  rw [left_jump H.std hv al (by omega) forward] at pos low
  rw [left_jump H.std hv f.size (by omega) left] at low
  exact ⟨⟨f.left,pt.path,exit left child,bot⟩,left,
    ⟨child,peer,old,rank.trans small,pos.trans_le low,low,next.le,next.gain⟩⟩

#print axioms PastNode.outside
#print axioms PastNode.forward
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
