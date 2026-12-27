import Inverse.VaultWalkInflate

/-! # Equality of subscripts suffices when an upgrade target first becomes counted -/
namespace Ytosk.Inverse.Extension
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

open V3Main.SeedPF ACpF
namespace Walk
variable {f f' : ColCall} {u' : T}

theorem fresh_floor (H : Data M p) (h : Ready M ρ rk i) (hj : j ∈ CL M i)
    (hn : j ∉ CL (M.take p) i) (hp : p ∈ children M j)
    (he : ρ.o j = psi (ρ.v j) y z) (hv : ρ.v i < t) : y ≤ psi t z z := by
  obtain ⟨hu,hcl⟩ := fresh H hj hn hp
  rcases hcl with hh|hh
  · rw [leaf_y h hj he hh];exact z_le _
  have h₂ := (root H.inv (cl_mem_children hj) hu).2.1
  have I := H.inv
  have hl' := (mem_children (cl_mem_children hj)).2
  have hc : Counted M i j := of_decide_eq_true (List.mem_filter.mp hj).2
  have hr := (h.rank _ h.size).2.1 j (cl_mem_children hj) hc.1 hc.2
  have h' : Ready M ρ rk j := ⟨h.cons,h.rank,hl',
    fun d hd hk => h.sub d hd (hk.trans hr),fun d hd hk => h.out d hd (hk.trans hr)⟩
  have ho := o_cl_loc h.cons hl' (h.child hj).2.1
    (fun d hd => ⟨(h'.child hd).2.2,o_psi_form h.cons (mem_children (cl_mem_children hd)).2⟩)
    (by simp [hh])
  have hy := (psi.inj (he.symm.trans ho)).2.1
  have hm : p ∈ CL M j := by simp [hh]
  have hpm : entry M 2 p = 0 := by
    by_contra hn'
    have hf := (mem_children_iff.mp hp).2
    have ht := (sInvXJ_std H.std.1 H.std.2).2 p j hn' hf
    have hb : Counted M j p := of_decide_eq_true (List.mem_filter.mp hm).2
    apply hb.1
    rw [col_eq_entries,bump,I.r0p _ _ hf,le_antisymm (I.z1c _ _ h₂ hp) ht,
      show entry M 2 p = 1 by have := I.z2 p;omega]
  obtain ⟨hop,hvp⟩ := h'.leaf hm H.len
  rw [hh,List.map_singleton,sumN_singleton ⟨(h'.child hm).2.2,_,_,hop⟩,
    hop,spArg_single,step,if_neg (fun h => T.not_lt_z _ h.1),add_z_left] at hy
  rw [hy]
  apply le_psi_sub
  rw [hvp,if_pos hpm]
  split
  · exact z_le _
  rw [add_one_eq_succ (h'.parent_ot hm)]
  exact succ_le_of_lt ((below h I hj hp h₂).trans_lt hv)

theorem last_large (h : Ready M ρ rk i) (I : SInv M) (hi : entry M 2 i = 0)
    (hh : Earlier M ρ rk i) (hg : Guard M i j)
    (hl : rk true d < rk true i) (hp : ColPath M (true,d) (false,j))
    (hn : CL M d ≠ []) (he : ρ.o d = psi (ρ.v d) y z) :
    ∃ t, ρ.v i < t ∧ psi t z z ≤ y := by
  rcases hp.cases_head with he'|⟨c,hc,hp'⟩
  · cases he'
  have hr := (decreases h.rank hc).trans hl
  have hv := end_guard h I hi hp' hr hg
  cases hc with
  | uncounted _ ht => contradiction
  | @counted _ e L hm hcl =>
    have hem : e ∈ CL M d := by simp [hcl]
    have he' := (mem_children (cl_mem_children hem)).2
    have he₁ := (h.rank e he').1.trans hr
    have he₂ : e ≠ i := by intro ht;subst e;exact Nat.lt_irrefl _ hr
    refine ⟨ρ.v e,strict_guard h hv.2 he₂ he₁,?_⟩
    obtain ⟨ho,hs⟩ := output h hh hm hl
    have harg := (psi.inj (he.symm.trans ho)).2.1
    have hdec := hh d hm hl
    obtain ⟨w,hw⟩ := o_psi_sub h.cons he'
    rw [sf_ot (h.sub _ he' he₁)] at hw
    have hot := h.out e he' hr
    rw [hw] at hot
    rw [hcl] at hdec hs
    rw [harg,hcl,(append_step hs hdec hw).1]
    exact om_le_step hot (append_step hs hdec hw).2

theorem fresh_pair (H : Data M p) (h : Ready M ρ rk i) (hh : Earlier M ρ rk i)
    {A C : List Nat} (he : CL M i = A ++ d::j::C)
    (hn : j ∉ CL (M.take p) i) (hp : p ∈ children M j)
    (hv : ρ.v j ≤ ρ.v d) : ρ.o j ≤ ρ.o d := by
  have hd : d ∈ CL M i := by simp [he]
  have hj : j ∈ CL M i := by simp [he]
  obtain ⟨y,hy⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hj)).2
  obtain ⟨w,hw⟩ := o_psi_sub h.cons (mem_children (cl_mem_children hd)).2
  rw [sf_ot (h.child hj).2.1] at hy
  rw [sf_ot (h.child hd).2.1] at hw
  rw [hy,hw]
  rcases lt_or_eq_of_le hv with ht|ht
  · exact (psi_lt_psi_z_iff.mpr (.inl ht)).le
  have hu := (fresh H hj hn hp).1
  obtain ⟨hi,h₂,h₁⟩ := root H.inv (cl_mem_children hj) hu
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hg : Guard M i j := ⟨anc0_of_child (cl_mem_children hj),
    le1_par1_up ⟨h.size,h.size,.refl⟩ h₁ (mem_children (cl_mem_children hj)).2⟩
  obtain ⟨L,e,hL,hpath⟩ := path X (A:=A++[d]) (C:=C) (j:=j) (i:=i) (by simp [he]) hu
  have hde : d = e := by simpa using congrArg List.getLast? hL
  subst e
  have hc : Counted M i d := of_decide_eq_true (List.mem_filter.mp hd).2
  have hl := (h.rank _ h.size).2.1 d (cl_mem_children hd) hc.1 hc.2
  have hs := cl_sorted M i
  rw [he] at hs
  have hdj := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 j (by simp)
  have hnil : CL M d ≠ [] := by
    intro hnil
    have hpd := (mem_children_iff.mp (cl_mem_children hd)).2
    have hpj := (mem_children_iff.mp (cl_mem_children hj)).2
    have hle := AC2.sib_le_lt H.inv.sibDec (cl_mem_children hd) (cl_mem_children hj) hdj
    rw [col_eq_entries,col_eq_entries,H.inv.r0p _ _ hpj,H.inv.r0p _ _ hpd] at hle
    unfold colLe at hle;dsimp only at hle
    have := X.r1s _ _ hpd
    have := par1_entry_lt h₁
    have hh := along h X hi hg (by omega : entry M 1 d = entry M 1 i + 1)
      (h.child hd).1 (skip hnil hpath)
    exact (hh.2 hdj.ne (by have := X.z2 d;omega)).ne ht
  obtain ⟨t,ht',hh'⟩ := last_large h H.inv hi hh hg hl hpath hnil hw
  rw [ht]
  exact psi_le_psi_arg ((fresh_floor H h hj hn hp hy ht').trans hh')

#print axioms fresh_pair
end Walk
end Ytosk.Inverse.Extension
