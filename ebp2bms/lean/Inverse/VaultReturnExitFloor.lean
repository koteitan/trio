import Inverse.VaultReturnExitRank

/-! # The untruncated source exit dominates the raised root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L P : List T} {w : T} {l : Nat}

theorem ExitPair.floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (f : MiddleSlot M x b i k a u m P w) (g : ExitPair M x b i a u m q l) :
    i+q+1 ≤ k ∧ (valuation M).v a ≤ (valuation M).v (i+q) := by
  have ci := cl_mem_children f.counted
  have hk := cl_mem_children last.child
  have hi := (mem_children ci).1.trans (mem_children ci).2
  have := v.finish.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have ru := g.rank H.std hv h.rank il.le f.counted
  obtain ⟨_,eq,path,hp,zero,_⟩ := g.right.span
  have hl := eq.trans il
  have gt := strict_guard h (le1_par1_up (le1_self hi) hp hl)
    (par_lt _ _ _ _ hp).ne' (ru.trans hr)
  have := par1_entry_lt hp
  have lt : i+q < k := by
    by_contra! hle
    exact not_anc_sib ci hk f.earlier.ne (anc_between path k f.earlier.le hle)
  refine ⟨lt,?_⟩
  have rk' := (h.rank _ (mem_children hk).2).1.trans (rank_at_child h last.child)
  have heart := last.heart
  rcases last.place with rfl|⟨ha,lev,top⟩
  · have := heart.mid
    rw [raised_one H h hk ((h.rank _ hi).1.trans hr) heart.bottom (by omega),
      add_one_eq_succ (h.sub _ hi ((h.rank _ hi).1.trans hr))]
    exact succ_le_of_lt gt
  have high : entry M 1 i < entry M 1 k := by have := heart.mid;omega
  obtain ⟨mid,bot⟩ := v.source.high _ ci (by have := f.inside;omega)
  rcases exit_next H.std ci mid bot heart.zero path hp zero hk f.earlier high top with
    jump|⟨child,_,jump⟩
  · rw [upgraded h hl (ru.trans hr) (by omega) zero jump]
    have := H.len
    have := f.inside
    exact f.above.le.trans ((prior_v_le H.std hv (by omega : i+m < i+u) (by omega : i+u ≤ p)
      (by omega)).trans ((grow H h hh (by omega : i+m < p)).2
        ((h.rank _ (mem_children ci).2).1.trans ((rank_at_child h f.counted).trans hr))))
  have rj := (((h.rank _ hl).2.2 (by omega)).2.1 zero _ jump).trans ru
  rw [upgraded h hl (ru.trans hr) (by omega) zero jump,last.value]
  rcases lt_or_eq_of_le (show i+q+1 ≤ k from lt) with l|eq
  · have ready : Ready M (valuation M) rk i :=
      ⟨h.cons,h.rank,hi,fun _ he sm => h.sub _ he (sm.trans hr),fun _ he sm => h.out _ he (sm.trans hr)⟩
    exact local_order H hv ht (fun _ _ _ nn _ sm _ _ _ _ => prev nn sm) ready
      (fun _ hx sm => hh _ hx (sm.trans hr)) child hk l high top rj rk'
  rw [eq]





theorem par_of_window (hs : standard M) (hl : c < M.length) (g : TRIO.le1 M i c)
    (eq : entry M 1 c = entry M 1 i+1) : par M 1 c = some i := by
  have X := (sInvXJ_std hs.1 hs.2).1
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 c)
  obtain ⟨a,lt,mid,bet⟩ := par1_facts hp
  have ic := row_one g
  by_cases e : m = i
  · rwa [e] at hp
  rcases anc0_total ic a with h|h
  · have := (le1_window hl ic).mp g m h a e
    omega
  have := bet i h ic (Ne.symm e) (by intro he;subst c;omega)
  omega



theorem ExitPair.left_par (hs : standard M) (v : FinalReplay M x y b i a r u P)
    (bl : b ≤ M.length) (il : i+u ≤ M.length) (g : ExitPair M x b i a u m q l) :
    par M 1 (x+q) = some x ∧ entry M 2 (x+q) = 0 := by
  have := v.len
  have := g.inside
  have := g.late
  obtain ⟨_,_,path,hp,bot,_⟩ := g.right.span
  have ch := g.right.child
  rw [children_take,List.mem_filter] at ch
  have mid := (v.source.high _ ch.1 (by omega)).1
  have := (par1_facts hp).2.2.2 (i+m) (anc0_of_child ch.1) path (mem_children ch.1).1.ne' (by omega)
  have := par1_entry_lt hp
  have gd := (v.start.guarded g.inside (by omega) (by omega)).mpr
    (le1_par1_up (le1_self (by omega)) hp (by omega))
  have base := v.start.base (by omega) (by omega)
  have he := v.start.middle g.inside
  rw [if_pos gd] at he
  have ez := e2_of_col (v.start _ g.inside)
  change entry M 2 (i+q) = entry M 2 (x+q) at ez
  exact ⟨par_of_window hs (by omega) gd (by omega),by omega⟩

theorem ExitPair.left_value (hs : standard M) (hv : Prior M) (v : FinalReplay M x y b i a r u P)
    (bl : b < M.length) (il : i+u ≤ M.length) (g : ExitPair M x b i a u m q l)
    (br : HighBranch M x (b-1)) (hz : entry M 2 x = 0) :
    ∃ j ∈ children M x, j < b ∧
      (valuation (M.take b)).v (x+q) = (valuation (M.take b)).v j := by
  have := v.len
  have := g.inside
  have := g.late
  obtain ⟨_,_,path,_,_,more⟩ := g.left.span
  rcases g.order.eq_or_lt with eq|lt
  · subst l
    obtain ⟨ch,jump⟩ := more (by omega) (by omega)
    exact ⟨_,ch,by omega,left_jump hs hv bl (by omega) jump⟩
  have ch := g.left.child
  rw [children_take,List.mem_filter] at ch
  obtain ⟨par,bot⟩ := g.left_par hs v bl.le il
  have ap := anc_between path (x+q) (by omega) (by omega)
  have dep := anc0_e0_lt (anc_between path (x+q+1) (by omega) (by omega)) (by omega)
  have X := (sInvXJ_std hs.1 hs.2).1
  have p := (mem_children_iff.mp ch.1).2
  have := X.r0p _ _ p
  obtain ⟨mid,top⟩ := br.high _ ch.1 (by omega)
  have := par1_entry_lt par
  have := (par1_facts par).2.2.2 _ (anc0_of_child ch.1) ap (mem_children ch.1).1.ne' (by omega)
  have jump := upg_of_anc_target (by omega : x+q+1 < M.length) (by omega) bot par
    (par1_of_child p (by omega)) (by
      rw [col_eq_entries,X.r0p _ _ p,hz,top,show entry M 1 (x+m) = entry M 1 (x+q) by omega])
    ap (by omega) (by omega)
  exact ⟨_,ch.1,by omega,left_jump hs hv bl (by omega) jump⟩

#print axioms ExitPair.left_value
#print axioms ExitPair.floor
#print axioms par_of_window
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
