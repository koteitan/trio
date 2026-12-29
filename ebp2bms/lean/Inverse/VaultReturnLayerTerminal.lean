import Inverse.VaultReturnLayerConflict

/-! # Bounding terminal changes by an exit or a lower link -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

structure Core (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b i k a u m : Nat)
    : Prop extends Span M x b i k a u m where
  zero : entry M 2 x = 0
  bot : entry M 2 a = 0
  prior : Before M p rk (rk true a)
  small : rk true a < rk true n
  low : LowBound M x b a u

theorem Core.exit_bound (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (ex : ExitPoint M x (x+m) (x+q)) (old : q < u) :
    (valuation M).v (a+q) ≤ (valuation (M.take b)).v (x+q) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  have := ex.path.le
  obtain ⟨mid,top⟩ := f.source.high _ f.left (by omega)
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std c.zero mid top (by omega) (anc_between c.active _ (by omega) (by omega)))
  have other := f.gap.toLayer.exit_point H.std ex old
  have hi := other.upper H hv ht h hh c.prior c.small c.bot f.right
    (f.target.high _ other.child (by omega)).1 (by omega)
    (bottom_rank H.std hv h.rank f.right other.path (by omega) other.bot)
  exact hi.trans_eq (c.stable.target.trans read.symm)

theorem Core.terminal (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (pt : PastNode M x u m q) (bot : entry M 2 (x+q) = 0)
    (lt : PastStrict M x b a q false)
    (rank : rk false (a+q) < rk true a) (end' : u = q+1)
    (guard : ∀ e p', upg M (a+q) = some e → par M 1 (a+q) = some p' → p' ≤ a) :
    False := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  have := pt.path.le
  have zero := (f.gap.bot _ pt.old).trans bot
  have growth := PastNode.growth f c.bound pt (rank.trans c.small) lt
  have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := growth.gain
  change (valuation (M.take b)).v (x+q) < (valuation M).v (a+q) at lt
  cases jump : upg M (a+q) with
  | none => exact gain.ne (plain H.std hv f.gap.room.le (by omega) zero jump).symm
  | some e =>
    obtain ⟨p',hp,_⟩ := upg_spec jump
    rcases (guard _ _ jump hp).lt_or_eq with below|equal
    · have sub := (f.gap.anc pt.old (by omega : m ≤ q)).mp pt.path
      have path := (anc0_of_child (cl_mem_children f.right)).trans sub
      have link : LowerLink M x (x+q) := by
        apply (f.gap.toLayer.lower pt.old (Nat.zero_le q)).mpr
        apply (lower_iff path (by omega)).mpr
        intro j aj jl gd
        obtain ⟨k',hk,sub'⟩ := le1_par1_down gd (by omega)
        rw [hp] at hk
        cases hk
        have := (row_one sub').le
        omega
      have low := lev_le_of_le (c.low q (by omega) pt.old link bot
        (by rw [show a+u-1=a+q by omega]; exact .refl _)).1
      have sl := Sibling.take (i:=b) H.std
      have sm := PastNode.rank H.std hv h.rank pt f.gap.toLayer f.right bot
      rw [(output h hh (by omega) (sm.trans c.small)).1,
        o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1
          (by rw [List.length_take];omega : x+q < (M.take b).length),lev_psi,lev_psi] at low
      exact lt.not_ge low
    subst p'
    exact lt.not_ge (c.exit_bound H hv ht h hh ⟨f.left,pt.path,
      (f.gap.toLayer.parent_iff H.std pt.old (k:=0)).mpr hp,bot⟩ pt.old)

end Layered

#print axioms Layered.Core.terminal
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
