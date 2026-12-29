import Inverse.VaultReturnGrowWeight

/-! # A strict index bound at each root reference controls the whole shifted subtree -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T}

theorem local_grow (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M)) (hp : p < M.length)
    (hr : Rk (M.take p) rk)
    (path : Anc0 (M.take p) i x) (end' : x+1 = (M.take p).length) (hz : entry (M.take p) 2 i = 0)
    (hd : d ∈ children (M.take p) i) (u : isOT U = true) (lt : (valuation (M.take p)).v i < U)
    (base : ∀ c, LocalNode (M.take p) i d c → par (M.take p) 1 c = some i →
      IndexGrows M p ((valuation (M.take p)).v i) U c) :
    ∀ n c, LocalNode (M.take p) i d c →
      (rk true c ≤ n → ShiftGrows M p ((valuation (M.take p)).v i) U c) ∧
      (rk false c ≤ n → IndexGrows M p ((valuation (M.take p)).v i) U c) := by
  let N := M.take p
  have st := Sibling.take (i:=p) hs
  obtain ⟨X,J⟩ := sInvXJ_std st.1 st.2
  have cons := consistent st.1 st.2
  have good := (hv _ hp).1.1
  have v := good.ot_v _ ((mem_children hd).1.trans (mem_children hd).2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c f
    have hl := f.size
    have rc := hr c hl
    have ci := (mem_children hd).1.trans_le f.inside.le
    constructor
    · intro hn
      by_cases high : (valuation N).v i < (valuation N).v c
      · apply shift_grows hs hv hg hp hl v u lt ((ih _ (rc.1.trans_le hn) c f).2 le_rfl)
        intro j hj
        have child := cl_mem_children hj
        have cnt : Counted N c j := of_decide_eq_true (List.mem_filter.mp hj).2
        have sub := ih _ ((rc.2.1 j child cnt.1 cnt.2).trans_le hn) j (f.down high child cnt.1)
        exact ⟨sub.1 le_rfl,sub.2 (hr _ (mem_children child).2).1.le⟩
      left
      apply sh_fix (good.ot_o c hl)
      rw [o_cl_eq cons good hl,lev_psi]
      exact high
    intro hn high
    have pos : entry (M.take p) 1 c ≠ 0 := by
      intro z
      rw [(cons _ hl).2,vRhs,if_pos z] at high
      exact T.not_lt_z _ high
    obtain ⟨m,hm⟩ := par1_exists X.e00 X.r01 (Nat.pos_of_ne_zero pos)
    rcases lt_trichotomy m i with sm|rfl|gt
    · exact (t_aboveB X J cons good hr path end' hz c ci (by omega) f.visible pos m hm sm high).elim
    · exact base c f hm high
    obtain ⟨node,above⟩ := f.parent st hd hm gt
    have ot := good.ot_v _ node.size
    have rank := rc.2.2 pos
    have cp : c < p := by rw [List.length_take] at hl;omega
    have fixed := read_prefix hs hv cp (par_lt _ _ _ _ hm) hp.le (.inl hm)
    have fix := ((ih _ ((rank.1 m hm).trans_le hn) m node).2 le_rfl above).resolve_right
      (fun l => l.not_ge (fixed.ge.trans (le_shf_self v u lt.le ot above.le)))
    by_cases bot : entry (M.take p) 2 c = 0
    · cases jump : upg (M.take p) c with
      | none =>
        have eq : (valuation (M.take p)).v c = add ((valuation (M.take p)).v m) one := by
          rw [(cons _ hl).2,vRhs,if_neg pos,if_pos bot,hm,jump]
          exact sf_ot (isOT_add ot isOT_one)
        left
        rw [eq,shf_add v u lt ot isOT_one above.le,fix,sh_one]
      | some k =>
        have eq := v_upg_eq cons hl pos bot jump (vOpt_ot good hl)
          (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
        have next := (ih _ ((rank.2.1 bot k jump).trans_le hn) k
          (f.target st hd hm gt jump)).2 le_rfl
        rw [entry_take M 1 cp] at pos
        rw [entry_take M 2 cp] at bot
        have eq' := v_upg_eq (consistent hs.1 hs.2) (cp.trans hp) pos bot (upg_of_take jump).2
          (vOpt_ot hg (cp.trans hp)) (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
        rw [eq] at high
        rw [eq,eq']
        exact next high
    apply index_bump hs hv hg hp v u lt hl pos bot hm above fix
    intro j hj eq k hk
    exact (ih _ ((rank.2.2 bot j hj eq k hk).trans_le hn) k
      (f.under st good hr high hm above.le hj eq hk)).1 le_rfl



theorem grow_exit (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M)) (hp : p < M.length)
    (br : HighBranch (M.take p) i x) (end' : x+1 = (M.take p).length) (hz : entry (M.take p) 2 i = 0)
    (hd : d ∈ children (M.take p) i) (u : isOT U = true) (lt : (valuation (M.take p)).v i < U)
    (fix : shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v d) = (valuation (M.take p)).v d)
    (fail : ¬ ShiftGrows M p ((valuation (M.take p)).v i) U d) :
    ∃ c, BranchExit (M.take p) i d c ∧
      (valuation M).v c ≤ shf ((valuation (M.take p)).v i) U ((valuation (M.take p)).v c) := by
  have st := Sibling.take (i:=p) hs
  obtain ⟨rk,hr⟩ := rk_std st.1 st.2
  obtain ⟨X,J⟩ := sInvXJ_std st.1 st.2
  have pd := (mem_children_iff.mp hd).2
  have := (mem_children hd).2
  obtain ⟨mid,top⟩ := br.high _ hd (by omega)
  have start : LocalNode (M.take p) i d d := by
    refine ⟨.refl _,(mem_children hd).2,?_,?_⟩
    · intro j h e
      rw [pd] at h;cases h
      have := bump_e1 e
      omega
    intro j h a ne
    exact (h.not_ge (anc0_par a ne pd).le).elim
  have bad : ¬ ∀ c, LocalNode (M.take p) i d c → par (M.take p) 1 c = some i →
      IndexGrows M p ((valuation (M.take p)).v i) U c :=
    fun base => fail ((local_grow hs hv hg hp hr br.path end' hz hd u lt base _ _ start).1 le_rfl)
  unfold IndexGrows at bad
  push Not at bad
  obtain ⟨c,node,par,_,changed,ge⟩ := bad
  have zero : entry (M.take p) 2 c = 0 := by
    by_contra h
    have pc := p1r_child X J ((anc0_of_child hd).trans node.inside)
      ((mem_children hd).1.trans_le node.inside.le) par h node.clear
    have eq : d = c := by
      by_contra ne
      exact (mem_children hd).1.not_ge (anc0_par node.inside ne pc).le
    exact changed (eq ▸ fix)
  have id := (mem_children hd).1
  have hl := node.size
  have dc := node.inside
  refine ⟨c,⟨hd,dc,par,zero,hl,?_⟩,ge⟩
  by_cases last : c+1 = (M.take p).length
  · exact .inl last
  right
  have ne : d ≠ c := by rintro rfl;omega
  have same := (par1_facts par).2.2.2 d (anc0_of_child hd) dc id.ne' ne
  have := par1_entry_lt par
  have := dc.le
  have form : col (M.take p) d = (entry (M.take p) 0 i+1,entry (M.take p) 1 c,entry (M.take p) 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hd).2,top,hz,show entry (M.take p) 1 d = entry (M.take p) 1 c by omega]
  by_cases deep : entry (M.take p) 0 i+1 < entry (M.take p) 0 (c+1)
  · have jump := upg_of_anc_target (by omega : c+1 < (M.take p).length) (by omega) zero par
      (par1_of_child (mem_children_iff.mp hd).2 (by omega)) form dc ne deep
    have eq := v_upg_eq (consistent st.1 st.2) hl (by omega) zero jump (vOpt_ot (hv p hp).1.1 hl)
      (fun _ _ _ _ h => (hv p hp).1.1.ot_o _ (mem_children h).2)
    exact (changed (by rw [eq,fix])).elim
  obtain ⟨k,hk,path⟩ := child_toward (anc_between br.path (c+1) (by omega) (by omega))
    (by omega) (by omega)
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = c+1 := by
    by_contra e
    have := anc0_e0_lt path e
    omega
  obtain ⟨high,last'⟩ := br.high _ hk (by omega)
  have hc := par1_of_child (mem_children_iff.mp hk).2 (by omega)
  have eq : col (M.take p) (c+1) = (entry (M.take p) 0 i+1,entry (M.take p) 1 c,entry (M.take p) 2 i+1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp hk).2,last',hz,
      show entry (M.take p) 1 (c+1) = entry (M.take p) 1 c by omega]
  refine ⟨hk,?_⟩
  unfold upg
  rw [if_neg (by omega),par]
  exact if_pos ⟨hc,eq⟩




#print axioms grow_exit
#print axioms local_grow
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
