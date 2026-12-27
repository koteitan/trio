import Inverse.IndexLayer

/-! # The finite tail after an arbitrary list of add units -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

structure Shape (N : Mat) (d j : Nat) : Prop where
  len : 1 < N.length
  root : col N 0 = (d,j,0)
  next : ∃ u, col N 1 = (d+1,j+1,u)
  rest : ∀ t, 1 < t → t < N.length → d+1 < entry N 0 t

theorem Shape.later (h : Shape N d j) (hi : 0 < i) (hl : i < N.length) : d < entry N 0 i := by
  rcases (show 1 ≤ i from hi).eq_or_lt with he|he
  · obtain ⟨_,hh⟩ := h.next
    rw [← he,e0_of_col hh];omega
  exact Nat.lt_of_succ_lt (h.rest i he hl)

structure Reads (N : Mat) (d j : Nat) (a s : T) : Prop extends Shape N d j where
  lt : a < s
  value : ∀ {P M : Mat} {ρ : Valn}, M = P ++ N → Cons M ρ → ρ.v P.length = a →
    isOT a = true → isOT (F 0 s) = true → ρ.o P.length = result a s

theorem adjacent (hf : col M p = (d,j,0)) (hg : col M (p+1) = (d+1,j+1,0))
    (hl : p+1 < M.length) (ht : ∀ i, p+1 < i → i < M.length → d+1 < entry M 0 i)
    (hc : Cons M ρ) (hv : ρ.v p = a) (ha : isOT a = true) :
    ρ.v (p+1) = add a one ∧ ρ.o p = sf (psi a (sumN [ρ.o (p+1)]) z) := by
  have hp : par M 0 (p+1) = some p :=
    (par0_spec M).mpr ⟨by omega,by rw [e0_of_col hf,e0_of_col hg];omega,by intros;omega⟩
  have hq : par M 1 (p+1) = some p := by
    rw [par,hp,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hf,e1_of_col hg];omega)]
  have hu : upg M (p+1) = none := by
    cases he : upg M (p+1) with
    | none => rfl
    | some c =>
      obtain ⟨m,hm,_,hh,he'⟩ := upg_spec he
      rw [hq] at hm;cases hm
      have hh' := e0_of_col hh
      rw [e0_of_col hf] at hh'
      rcases he' with rfl|⟨hanc,hlt⟩
      · have := ht _ (by exact Nat.lt_succ_self _) (upg_succ_lt he);omega
      have ht' := anc0_e0_lt hanc hlt.ne
      rw [e0_of_col hg] at ht';omega
  have hk : children M p = [p+1] := by
    apply children_eq_of (by simp)
    intro i
    rw [List.mem_singleton]
    refine ⟨fun ⟨hi,hi'⟩ => ?_, by rintro rfl;exact ⟨hl,hp⟩⟩
    obtain ⟨hh,_,hg'⟩ := (par0_spec M).mp hi'
    by_contra hn
    have h₁ := hg' (p+1) (by omega) (by omega)
    rw [e0_of_col hg] at h₁
    have := ht i (by omega) hi;omega
  constructor
  · rw [(hc _ hl).2,vRhs,e1_of_col hg,e2_of_col hg,if_neg (by omega),if_pos rfl,hq,vOpt,hv,hu]
    exact sf_ot (isOT_add ha rfl)
  rw [(hc _ (by omega : p < M.length)).1,oRhs,hv,hk,List.map_singleton,cnt,
    if_neg (by rw [hg,bump];simp),if_neg (fun h => noUpgrade (e2_of_col hg) h.1)]

theorem pair (d j : Nat) (a : T) : Reads [(d,j,0),(d+1,j+1,0)] d j a (add a one) := by
  refine ⟨⟨by simp,rfl,⟨0,rfl⟩,by simp;intros;omega⟩,lt_add_principal _ _ _,?_⟩
  intro P M ρ he hc hv ha hs
  have hl : M.length = P.length+2 := by simp [he]
  have hh := adjacent (d := d) (j := j) (by rw [he];exact Blocks.col_right _ _ 0)
    (by rw [he,Blocks.col_right];rfl) (by omega) (by intros;omega) hc hv ha
  have hk : children M (P.length+1) = [] := by
    apply children_eq_of (by simp)
    intro i
    simp only [List.not_mem_nil,iff_false]
    rintro ⟨hi,hp⟩
    have := par_lt _ _ _ _ hp;omega
  have ho : isOT (Om (add a one)) = true := (isOT_psi_iff.mp hs).2.1
  rw [hh.2,(hc _ (by omega : P.length+1 < M.length)).1,oRhs,hh.1,hk,List.map_nil,sumN_nil,
    ← show Om (add a one) = psi (add a one) z z from rfl,sf_ot ho,sumN_single ho]
  exact sf_ot (valid ha hs)


theorem Reads.plain (h : Reads N (d+1) (j+1) (add a one) s) :
    Reads ((d,j,0)::N) d j a s := by
  have hl := h.len
  have hh : Shape ((d,j,0)::N) d j := by
    refine ⟨by simp;omega,rfl,⟨0,h.root⟩,?_⟩
    rintro (_|i) hi hi'
    · omega
    exact h.later (i := i) (by omega) (by simpa using hi')
  refine ⟨hh,lt_trans (lt_add_principal _ _ _) h.lt,?_⟩
  intro P M ρ he hc hv ha hs
  have he' : M = (P ++ [(d,j,0)]) ++ N := by simp [he]
  have hu : M.length = P.length + (N.length+1) := by simp [he]
  have ho := adjacent (d := d) (j := j) (by rw [he];exact Blocks.col_right _ _ 0)
    (by rw [he,Blocks.col_right];exact h.root) (by omega) (by
      intro i hi hi'
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show P.length ≤ i by omega)
      rw [he,Blocks.ent_right]
      exact hh.rest _ (by omega) (by simp;omega)) hc hv ha
  have hb : isOT (add a one) = true := isOT_add ha rfl
  have hr := h.value he' hc (by simpa using ho.1) hb hs
  simp only [List.length_append,List.length_singleton] at hr
  rw [ho.2,hr,sumN_single (valid hb hs)]
  exact compress ha hb hs (lt_add_principal _ _ _).le h.lt

#print axioms Reads.plain
end Ytosk.Inverse.Index
