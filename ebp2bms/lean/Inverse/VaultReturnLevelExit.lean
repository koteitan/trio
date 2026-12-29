import Inverse.VaultReturnLevelStop

/-! # A forward upgrade transfers the comparison to the next sibling at any depth -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem ExitPoint.forward (hs : standard M) (g : ExitPoint M x c l) (zero : entry M 2 x = 0)
    (next : l+1 ∈ children M x) (mid : entry M 1 (l+1) = entry M 1 x+1)
    (top : entry M 2 (l+1) = 1) : upg M l = some (l+1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have eq := T0H10Core.par1_row_eq_succ X.r1s g.par
  have := (mem_children next).2
  unfold upg
  rw [if_neg (by have := g.bot;omega),g.par]
  exact if_pos ⟨par1_of_child (mem_children_iff.mp next).2 (by omega),by
    rw [entry_col M (l+1),X.r0p _ _ (mem_children_iff.mp next).2,top,zero,mid,eq]⟩

theorem ExitPoint.rank_forward (_hs : standard M) (h : Ready M (valuation M) rk n)
    (g : ExitPoint M x c l) (hr : rk true x < rk true n)
    (sm : rk true l < rk true x) (jump : upg M l = some (l+1))
    (hl : l < M.length) :
    rk false (l+1) < rk true x ∧ (valuation M).v l = (valuation M).v (l+1) := by
  have lt := (h.rank _ hl).1.trans sm
  have pos : entry M 1 l ≠ 0 := by have := par1_entry_lt g.par;omega
  exact ⟨(((h.rank _ hl).2.2 pos).2.1 g.bot _ jump).trans lt,upgraded h hl (lt.trans hr) pos g.bot jump⟩

theorem forward_output (hs : standard M) (hv : Prior M) (hl : b < M.length)
    (len : l+1 < b) (jump : upg M l = some (l+1)) :
    (valuation (M.take b)).o l = Om ((valuation (M.take b)).v (l+1)) := by
  have st := Sibling.take (i:=b) hs
  rw [o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1 (by rw [List.length_take];omega : l < (M.take b).length),
    empty_of_forward st (by rw [upg_take M len,jump]),left_jump hs hv hl len jump]
  rfl

theorem LevelTrack.exit_index (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n)
    (f : StableFrame M x b a r u m) (pt : LevelTrack M rk x b a u m l)
    (zero : entry M 2 x = 0) (bot : entry M 2 a = 0)
    (old : l+1 < u) (child : x+l+1 ∈ children M x) :
    IndexSlot M rk x b a u (l+1) ∧
    (valuation (M.take b)).o (x+l) = Om ((valuation (M.take b)).v (x+(l+1))) ∧
    (valuation M).o (a+l) = Om ((valuation M).v (a+(l+1))) := by
  have := f.len
  have := f.size
  have al := f.gap.size
  have := pt.path.le
  have peer := (f.gap.same.child_iff H.std (by omega) al.le old).mp child
  have lc : ExitPoint M x (x+m) (x+l) := ⟨f.left,pt.path,pt.parent,pt.zero⟩
  have rc := pt.copy H.std f.gap.same (by omega) al.le (cl_mem_children f.right)
  obtain ⟨mid,top⟩ := f.source.high _ child (by omega)
  obtain ⟨mid',top'⟩ := f.target.high _ peer (by omega)
  have jump := lc.forward H.std zero child mid top
  have jump' := rc.forward H.std bot peer mid' top'
  obtain ⟨small,right⟩ := rc.rank_forward H.std h hr pt.smaller jump' (by omega)
  have source := forward_output H.std hv f.size (by omega) jump
  have target : (valuation M).o (a+l) = Om ((valuation M).v (a+l+1)) := by
    rw [(output h hh (by omega) (pt.smaller.trans hr)).1,empty_of_forward H.std jump',right];rfl
  refine ⟨?_,source,target⟩
  have raw := forward_output H.std hv al (by omega) jump'
  have inc := pt.change.resolve_left (fun path =>
    not_anc_sib lc.child child (by omega)
      (anc_between (lc.path.trans path) _ (by omega) (by omega)))
  have low := lev_le_of_le pt.low
  have upper := lev_le_of_le pt.high
  rw [raw,source,Om,Om,lev_psi,lev_psi] at low
  rw [target,source,Om,Om,lev_psi,lev_psi] at upper
  rw [raw,target] at inc
  have sa := Sibling.take (i:=a+u) H.std
  have hp : par (M.take (a+u)) 1 (a+l) = some a := by rw [par_take M 1 _ (by omega),rc.par]
  have pos := guard_high sa (hv _ al).1.1 (le1_par1_up
    (le1_self (by rw [List.length_take];omega)) hp (by rw [List.length_take];omega))
    (par_lt _ _ _ _ hp)
  have root := read_prefix H.std hv (by omega : a+l < a+u) (par_lt _ _ _ _ rc.par) al.le (.inl hp)
  rw [root,left_jump H.std hv al (by omega) jump'] at pos
  refine ⟨child,peer,old,small,pos.trans_le low,low,upper,(low.trans upper).lt_of_ne ?_⟩
  intro he
  exact inc.ne (congrArg Om he)


#print axioms LevelTrack.exit_index
#print axioms ExitPoint.rank_forward
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
