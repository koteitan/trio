import Inverse.VaultReturnClosedBranch

/-! # The only unfixed direct reference is the exit -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem guard_high (hs : standard M) (hg : Good3 M (valuation M))
    (g : TRIO.le1 M i j) (lt : i < j) : (valuation M).v i < (valuation M).v j := by
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have ready : Ready M (valuation M) rk j :=
    ⟨consistent hs.1 hs.2,hr,g.2.1,fun _ hl _ => hg.ot_v _ hl,fun _ hl _ => hg.ot_o _ hl⟩
  exact strict_guard ready g lt.ne' (hr _ g.2.1).1

theorem local_guard (hs : standard M) (hg : Good3 M (valuation M))
    (hd : d ∈ children M i) (path : Anc0 M d k) (nb : TNB M k) (g : TRIO.le1 M i k) :
    LocalNode M i d k := by
  refine ⟨path,g.2.1,nb,?_⟩
  intro p h a _
  apply guard_high hs hg _ h
  have ap : Anc0 M i p := anc_between ((anc0_of_child hd).trans path) p h.le a.le
  exact (le1_window (a.le.trans_lt g.2.1) ap).mpr (fun j aj jp ne =>
    (le1_window g.2.1 ((anc0_of_child hd).trans path)).mp g j aj (jp.trans a) ne)

variable {U : T}

theorem BranchExit.still (f : BranchExit M i d c) (hl : c+1 < M.length)
    (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (br : HighBranch M i x) (le : c+1 ≤ x) (hz : entry M 2 i = 0)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (fix : shf ((valuation M).v i) U ((valuation (M.take (c+1))).v d) =
      (valuation (M.take (c+1))).v d)
    (path : Anc0 M d k) (nb : TNB (M.take (c+1)) k) (g : TRIO.le1 (M.take (c+1)) i k) :
    ((valuation (M.take (c+1))).o k = (valuation M).o k →
      sh ((valuation M).v i) U ((valuation (M.take (c+1))).o k) = (valuation (M.take (c+1))).o k) ∧
    ((valuation (M.take (c+1))).v k = (valuation M).v k →
      shf ((valuation M).v i) U ((valuation (M.take (c+1))).v k) = (valuation (M.take (c+1))).v k) := by
  let N := M.take (c+1)
  have st : standard N := Sibling.take (i:=c+1) hs
  obtain ⟨rk,hr⟩ := rk_std st.1 st.2
  obtain ⟨X,J⟩ := sInvXJ_std st.1 st.2
  have good := (hv _ hl).1.1
  have dc := f.path.le
  have id := (mem_children f.child).1
  obtain ⟨mid,top⟩ := br.high _ f.child (by omega)
  have pd : Ytosk.par N 0 d = some i := (mem_children_iff.mp f.old_child).2
  have mid' : entry N 1 d = entry N 1 i+1 := by
    unfold N;rw [entry_take M 1 (by omega),entry_take M 1 (by omega),mid]
  have top' : entry N 2 d = 1 := by unfold N;rw [entry_take M 2 (by omega),top]
  have zero : entry N 2 i = 0 := by unfold N;rw [entry_take M 2 (by omega),hz]
  have root := read_prefix hs hv (by omega : d < c+1) id hl.le
    (.inl (par1_of_child pd (show entry N 1 i < entry N 1 d by omega)))
  have size : c+1 = N.length := by unfold N;rw [List.length_take];omega
  have link : Anc0 N d c := anc0_to_take f.path (by omega : c < c+1)
  have node := local_guard st good f.old_child (anc0_to_take path (Nat.lt_succ_of_le (f.bounded hl path))) nb g
  have above := guard_high st good g (id.trans_le path.le)
  rw [← root] at lt fix ⊢
  suffices base : ∀ z, LocalNode N i d z → Ytosk.par N 1 z = some i →
      (valuation N).v z = (valuation M).v z →
      shf ((valuation N).v i) U ((valuation N).v z) = (valuation N).v z by
    have both := local_still hs hv hg hl hr ((anc0_of_child f.old_child).trans link)
      size zero f.old_child u lt base (rk true k) k node
    exact ⟨both.1 le_rfl,both.2 (hr k g.2.1).1.le above⟩
  intro z node par same
  have dz := node.inside.le
  have zl := node.size
  by_cases bot : entry N 2 z = 0
  · have ne : d ≠ z := by rintro rfl;omega
    have zc : z ≠ c := by
      rintro rfl
      exact (f.outside hl hs hv hg (by omega) br le).ne same
    have z' := anc_between link (z+1) (by omega) (by omega)
    have := anc0_e0_lt z' (by omega)
    have depth : entry N 0 d = entry N 0 i+1 := X.r0p _ _ pd
    have := par1_entry_lt par
    have := (par1_facts par).2.2.2 d (anc0_of_child f.old_child) node.inside id.ne' ne
    have jump := upg_of_anc_target (by omega : z+1 < N.length) (by omega) bot par
      (par1_of_child pd (by omega)) (by
        rw [col_eq_entries,depth,zero,top',show entry N 1 d = entry N 1 z by omega])
      node.inside ne (by omega)
    have eq := v_upg_eq (consistent st.1 st.2) zl (by omega) bot jump (vOpt_ot good zl)
      (fun _ _ _ _ h => good.ot_o _ (mem_children h).2)
    rw [eq];exact fix
  have pc := p1r_child X J ((anc0_of_child f.old_child).trans node.inside)
    (id.trans_le dz) par bot node.clear
  have eq : d = z := by
    by_contra ne
    exact id.not_ge (anc0_par node.inside ne pc).le
  exact eq ▸ fix


#print axioms BranchExit.still
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
