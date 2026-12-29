import Inverse.VaultReturnHighCases

/-! # Subscripts of high grandchildren before and after a return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem grand_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (zero : entry M 2 i = 0) (child : c ∈ CL M i)
    (mid : entry M 1 c = entry M 1 i+1)
    (leaf : u ∈ CL M c) (same : entry M 1 u = entry M 1 c) (hz : entry M 2 u = 0) :
    (valuation M).v u ≤ (valuation M).v c := by
  have ch := cl_mem_children child
  have cu := cl_mem_children leaf
  have ci := (mem_children ch).1
  have cl := (mem_children ch).2
  have hi := ci.trans cl
  have ul := (mem_children cu).2
  have rc := rank_at_child h child
  have ru := (h.rank _ ul).1.trans ((rank_at_child h leaf).trans rc)
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have par := par1_same_of_eq ul (mem_children_iff.mp cu).2 same hp
  have X := (sInvXJ_std H.std.1 H.std.2).1
  cases hu : upg M u with
  | none =>
    have lt := strict_guard h (le1_par1_up (le1_self hi) hp cl) ci.ne'
      ((h.rank _ cl).1.trans (rc.trans hr))
    have ot := h.sub _ hi ((h.rank _ hi).1.trans hr)
    rw [(h.cons _ ul).2,vRhs,if_neg (by omega),if_pos hz,par,hu]
    change sf (add ((valuation M).v i) one) ≤ _
    rw [add_one_eq_succ ot,sf_ot (isOT_succ ot)]
    exact succ_le_of_lt lt
  | some k =>
    rw [upgraded h ul (ru.trans hr) (by omega) hz hu]
    obtain ⟨j,hp',hk,col',alt⟩ := upg_spec hu
    rw [par] at hp'
    obtain rfl := Option.some.inj hp'
    have kl := (upg_lt ul hu)
    have kc : k ∈ children M i := mem_children_iff.mpr ⟨kl,par0_of_upgshape hk (e0_of_col col')⟩
    rcases alt with rfl|⟨path,_⟩
    · have rj := (((h.rank _ ul).2.2 (by omega)).2.1 hz _ hu).trans ru
      have ready : Ready M (valuation M) rk i :=
        ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
      exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
        (fun _ hx sm => hh _ hx (sm.trans hr)) ch kc (by have := (mem_children cu).1;omega)
        (par1_entry_lt hk) ((e2_of_col col').trans (by rw [zero])) ((h.rank _ cl).1.trans rc) rj
    have eq := anc0_eq_of_e0 path (anc0_of_child cu)
      ((e0_of_col col').trans (X.r0p _ _ (mem_children_iff.mp ch).2).symm)
    rw [eq]

theorem grand_jump (hs : standard M) (zero : entry M 2 i = 0)
    (child : c ∈ children M i) (mid : entry M 1 c = entry M 1 i+1) (bot : entry M 2 c = 1)
    (leaf : u ∈ children M c) (same : entry M 1 u = entry M 1 c) (hz : entry M 2 u = 0)
    (ul : u+1 < M.length) (path : Anc0 M c (u+1)) : upg M u = some c := by
  rcases same_row_next hs zero child mid bot leaf same hz ul ((anc0_of_child child).trans path) with jump|⟨next,_⟩
  · exact jump
  exact (not_anc_sib child next (by have := (mem_children leaf).1;omega) path).elim

variable {D F : List Nat} {l : Nat}

structure HighGrand (M : Mat) (x m l : Nat) : Prop where
  child : x+m ∈ children M x
  mid : entry M 1 (x+m) = entry M 1 x+1
  top : entry M 2 (x+m) = 1
  leaf : x+l ∈ children M (x+m)
  same : entry M 1 (x+l) = entry M 1 (x+m)
  zero : entry M 2 (x+l) = 0

theorem StableTail.grands (hs : standard M) (f : StableFrame M x b a r u m)
    (y : StableTail M x b a u m l D F) (high : entry M 1 (x+l) = entry M 1 x+1) :
    HighGrand M x m l ∧ HighGrand M a m l ∧ l < u ∧ a+l ∈ CL M (a+m) := by
  have := f.inside
  have := f.len
  have := f.size
  have := f.gap.size
  obtain ⟨A,ea,er,_,ef⟩ := y.old
  obtain ⟨mid,top⟩ := f.source.high _ f.left (by omega)
  obtain ⟨mid',top'⟩ := f.target.high _ (cl_mem_children f.right) (by omega)
  obtain ⟨lc,ll,lz⟩ := old_zero hs top (show x+l ∈ CL (M.take (x+u)) (x+m) by simp [ea])
  obtain ⟨rc,rl,rz⟩ := old_zero hs top' (show a+l ∈ CL (M.take (a+u)) (a+m) by simp [er])
  have par := par1_same_of_eq (mem_children lc).2 (mem_children_iff.mp lc).2 (high.trans mid.symm)
    (par1_of_child (mem_children_iff.mp f.left).2 (by omega))
  have gd := le1_par1_up (le1_self (by omega)) par (mem_children lc).2
  have he := f.gap.same.middle (by omega : l < u)
  rw [if_pos gd] at he
  have := f.gap.same.base f.gap.pos (by omega)
  exact ⟨⟨f.left,mid,top,lc,by omega,lz⟩,⟨cl_mem_children f.right,mid',top',rc,by omega,rz⟩,by omega,by simp [ef]⟩


#print axioms grand_upper
#print axioms grand_jump
#print axioms StableTail.grands
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
