import Inverse.VaultReturnExitOrder

/-! # Propagate a strict shifted comparison through the last counted child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U : T}

theorem shift_row {A : List T} (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (h : Row A) : Row (A.map (sh V U)) := by
  constructor
  · rw [List.forall_mem_map]
    intro a ha
    obtain ⟨ot,s,t,rfl⟩ := h.1 a ha
    exact ⟨isOT_sh v u lt ot,sh_single _ _⟩
  rw [List.pairwise_map]
  exact h.2.imp_of_mem (fun ha hb le => sh_le_sh v u lt.le (h.1 _ hb).1 (h.1 _ ha).1 le)

theorem shift_bare (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (hc : c < p)
    (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (sub : V < (valuation (M.take p)).v c →
      shf V U ((valuation (M.take p)).v c) = (valuation (M.take p)).v c ∨
        shf V U ((valuation (M.take p)).v c) < (valuation M).v c)
    (move : sh V U ((valuation (M.take p)).o c) ≠ (valuation (M.take p)).o c)
    {a b w t : T} (old : sh V U ((valuation (M.take p)).o c) = psi a b z)
    (new : (valuation M).o c = psi w t z) : b = z ∨ a = w := by
  have st := Sibling.take (i:=p) hs
  have len : c < (M.take p).length := by rw [List.length_take];omega
  have good := (hv _ hl).1.1
  have gt : V < (valuation (M.take p)).v c := by
    by_contra h
    apply move
    apply sh_fix (good.ot_o _ len)
    rw [o_cl_eq (consistent st.1 st.2) good len,lev_psi]
    exact h
  rw [o_cl_eq (consistent st.1 st.2) good len,sh_psi_gt gt] at old
  rw [o_cl_eq (consistent hs.1 hs.2) hg (hc.trans hl)] at new
  by_cases h : topped (M.take p) c = true
  · left
    rw [Walk.empty (sInvXJ_std st.1 st.2).1.toSInv len h] at old
    exact (psi.inj old).2.1.symm.trans sh_z
  have eq := frozen hs hv hc hl.le h
  have fixed := (sub gt).resolve_right (fun l =>
    l.not_ge (eq.ge.trans (le_shf_self v u lt.le (good.ot_v _ len) gt.le)))
  exact .inr ((psi.inj old).1.symm.trans (fixed.trans (eq.trans (psi.inj new).1)))

def ShiftGrows (M : Mat) (p : Nat) (V U : T) (c : Nat) :=
  sh V U ((valuation (M.take p)).o c) = (valuation (M.take p)).o c ∨
  sh V U ((valuation (M.take p)).o c) < (valuation M).o c

def IndexGrows (M : Mat) (p : Nat) (V U : T) (c : Nat) :=
  V < (valuation (M.take p)).v c →
    shf V U ((valuation (M.take p)).v c) = (valuation (M.take p)).v c ∨
    shf V U ((valuation (M.take p)).v c) < (valuation M).v c

theorem shift_grows (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (hl : p < M.length) (hc : c < (M.take p).length)
    (v : isOT V = true) (u : isOT U = true) (lt : V < U)
    (sub : IndexGrows M p V U c)
    (children' : ∀ j ∈ CL (M.take p) c, ShiftGrows M p V U j ∧ IndexGrows M p V U j) :
    ShiftGrows M p V U c := by
  have st := Sibling.take (i:=p) hs
  have cons := consistent st.1 st.2
  have good := (hv _ hl).1.1
  have cm := hc
  rw [List.length_take] at cm
  by_cases gt : V < (valuation (M.take p)).v c
  · rcases sub gt with fix|inc
    · by_cases all : ∀ j ∈ CL (M.take p) c, sh V U ((valuation (M.take p)).o j) = (valuation (M.take p)).o j
      · exact .inl (fixed_output st good hc v u lt gt fix all)
      push Not at all
      obtain ⟨j,hj,ne⟩ := all
      obtain ⟨A,B,e⟩ := List.append_of_mem hj
      obtain ⟨R,er,stable,root⟩ := extend hs hv hl.le e
      have inc := (children' _ hj).1.resolve_left ne
      have moved := (le_sh v u lt.le (good.ot_o _ (mem_children (cl_mem_children hj)).2)).trans_lt inc
      cases B with
      | cons k B =>
        rw [← List.singleton_append (x:=j),← List.append_assoc] at e
        obtain ⟨_,_,eq,_⟩ := extend hs hv hl.le e
        exact (moved.ne (by simpa using congrArg List.getLast? eq.symm)).elim
      | nil =>
        have before : (A.map (valuation (M.take p)).o).map (sh V U) = A.map (valuation M).o := by
          rw [← stable,List.map_map]
          apply List.map_congr_left
          intro a ha
          have mem : a ∈ CL (M.take p) c := by rw [e];exact List.mem_append_left _ ha
          have eq : (valuation M).o a = (valuation (M.take p)).o a := by
            obtain ⟨D,E,rfl⟩ := List.append_of_mem ha
            rw [List.map_append,List.map_cons,List.map_append,List.map_cons] at stable
            exact (prefix_slot stable (by simp)).2
          rw [Function.comp_apply,eq]
          exact (children' _ mem).1.resolve_right (fun l =>
            l.not_ge (eq.le.trans (le_sh v u lt.le (good.ot_o _ (mem_children (cl_mem_children mem)).2))))
        have old := cl_vals cons good hc
        have new := consistent hs.1 hs.2
        have terms := fun a ha => (old.1 a ha).1
        obtain ⟨_,s,t,out⟩ := single_o new hg (by
          have := (mem_children (cl_mem_children hj)).2
          rw [List.length_take] at this;omega : j < M.length)
        right
        rw [o_cl_eq cons good hc,o_cl_eq new hg (by omega : c < M.length),sh_psi_gt gt,sh_z,
          ← sh_spArg v u lt (good.ot_v _ hc) gt.le (b:=z) rfl (isOT_sumN _ terms) (.inl gt),
          sh_sumN v u lt terms,sh_z,fix,root]
        apply psi_lt_psi_z_iff.mpr
        refine .inr ⟨rfl,?_⟩
        apply Divergence.compare (cl_vals new hg (by omega : c < M.length)) (shift_row v u lt old)
        refine ⟨A.map (valuation M).o,R.map (valuation M).o,[sh V U ((valuation (M.take p)).o j)],s,t,
          by rw [er,List.map_append,List.map_cons,out],
          by rw [e,List.map_append,List.map_singleton,List.map_append,List.map_singleton,before],?_⟩
        intro a b hm
        have h := List.mem_singleton.mp hm
        refine ⟨h.trans_lt (inc.trans_eq out),?_⟩
        intro hy _ ha
        have := (mem_children (cl_mem_children hj)).2
        rw [List.length_take] at this
        rcases shift_bare hs hv hg hl (by omega : j < p) v u lt (children' _ hj).2 ne h.symm out with he|he
        · subst b;exact ((z_le _).not_gt hy).elim
        exact (ha.ne he).elim
    right
    rw [o_cl_eq cons good hc,o_cl_eq (consistent hs.1 hs.2) hg (by omega : c < M.length),
      sh_psi_gt gt,sh_z]
    exact psi_lt_psi_z_iff.mpr (.inl inc)
  left
  apply sh_fix (good.ot_o _ hc)
  rw [o_cl_eq cons good hc,lev_psi]
  exact gt

#print axioms shift_grows


#print axioms shift_bare
#print axioms shift_row
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
