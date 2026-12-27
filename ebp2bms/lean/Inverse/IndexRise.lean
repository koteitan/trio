import Inverse.IndexRail

/-! # Reading a final ladder through the index blocks -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {y : T}

structure Rise (M : Mat) (d j : Nat) (a s y : T) : Prop extends Shape M d j where
  lt : a < s
  value : ∀ {P N : Mat} {ρ : Valn}, N = P ++ M → Cons N ρ → ρ.v P.length = a →
    isOT a = true → Gap s y → ρ.o P.length = psi a (psi s y z) z

theorem Rise.plain (h : Rise N (d+1) (j+1) (add a one) s y) :
    Rise ((d,j,0)::N) d j a s y := by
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
  rw [ho.2,hr,sumN_single (hs.valid hb)]
  exact hs.compress ha hb (lt_add_principal _ _ _).le h.lt

theorem Rise.cons (h : Rise N ((j+1)*2) (j+1) (add a (unit L)) s y) (hd : Placed 0 L) :
    Rise (block j L ++ N) (j*2) j a s y := by
  refine ⟨shape_block (.inr h.toShape),lt_trans (unit_gt hd a) h.lt,?_⟩
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc] at he
  have hh := layer he (.inr (.inl h.toShape)) hd.1 hc
  have hl : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hi : P.length + Layers.size 0 L+1 < M.length := by
    rw [he,List.length_append,hl];exact Nat.add_lt_add_left h.len _
  have ht := edge_value hh hc hv ha hd hi (by rw [← hl,he,Blocks.col_right,Nat.add_comm 1];exact h.next)
  have hv' := h.value he hc (by rw [hl,ht]) (isOT_add ha (single hd).1) hg
  rw [hl] at hv'
  exact hg.prepend hh hc hv ha hd (by omega) h.lt (unit_gt hd a).le hv'

theorem Rise.roots (h : Rise M 0 0 z s y) (hs : Std M) (hg : Gap s y) :
    Stack.Roots M (psi z (psi s y z) z) := by
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt h.len),fun _ hi hi' => h.later hi hi'⟩
  apply Stack.Roots.atom ⟨hg.ot,_,_,rfl⟩
  intro P ρ r hc _
  have hv : ρ.v P.length = z := by
    have he : col (P++M) P.length = (0,0,0) := (Blocks.col_right P M 0).trans h.root
    rw [(hc _ (by simp;have := h.len;omega : P.length < (P++M).length)).2,vRhs,if_pos (e1_of_col he)]
  rw [ha.roots_eq hs,List.map_singleton,Nat.add_zero,h.value (P := P) rfl hc hv rfl hg]


theorem rail_head (d j n : Nat) : rail d j (n+1) = (d,j,0) :: rail (d+1) j n := by
  simp only [rail,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  exact List.map_congr_left fun i _ => by simp;omega

theorem rail_col (hi : i < n) : col (rail d j n) i = (d+i,j,0) := by
  simp [col,rail,List.getD_eq_getElem?_getD,hi]

theorem straight (d j n : Nat) (a : T) :
    Rise ((d,j,0)::rail (d+1) (j+1) (n+1)) d j a (add a one) (tower (add a one) z n) := by
  have hh : Shape ((d,j,0)::rail (d+1) (j+1) (n+1)) d j := by
    refine ⟨by simp,rfl,⟨0,by rw [rail_head];rfl⟩,?_⟩
    rintro (_|i) hi hi'
    · omega
    change d+1 < entry (rail (d+1) (j+1) (n+1)) 0 i
    rw [e0_of_col (rail_col (by simpa using hi'))];omega
  refine ⟨hh,lt_add_principal _ _ _,?_⟩
  intro P M ρ he hc hv ha hg
  let p := P.length+1
  have hl : M.length = p+n+1 := by simp [he,p];omega
  have hf : col M P.length = (d,j,0) := by rw [he];exact Blocks.col_right _ _ 0
  have h : Rail M p (d+1) j n := by
    rw [show p = (P ++ [(d,j,0)]).length by simp [p]]
    exact
      (railway (P := P ++ [(d,j,0)]) (d := d+1) (j := j) (n := n) (M := M)
        (Q := []) (by simp [he]) (by simp))
  have h0 : col M p = (d+1,j+1,0) := h.atCol 0 (Nat.zero_le _)
  have hp : par M 0 p = some P.length :=
    (par0_spec M).mpr ⟨by omega,by rw [e0_of_col hf,e0_of_col h0];omega,by intros;omega⟩
  have hq : par M 1 p = some P.length := by
    rw [par,hp,climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hf,e1_of_col h0];omega)]
  have vs (i : Nat) (hi : i ≤ n) : ρ.v (p+i) = add a one := by
    have hu : upg M (p+i) = none := by
      cases e : upg M (p+i) with
      | none => rfl
      | some k =>
        obtain ⟨m,hm,hx,ht,hk⟩ := upg_spec e
        rw [h.first hq hi] at hm;cases hm
        have hk' : P.length < k := by
          exact par_lt _ _ _ _ hx
        obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ k by omega)
        have hlt : l ≤ n := by
          rcases hk with hu|⟨_,hu⟩
          · have := upg_succ_lt e;omega
          omega
        rw [h.atCol l hlt,e2_of_col hf] at ht;simp at ht
    rw [(hc _ (by omega : p+i < M.length)).2,vRhs,e1_of_col (h.atCol _ hi),e2_of_col (h.atCol _ hi),
      if_neg (by omega),if_pos rfl,h.first hq hi,vOpt,hv,hu]
    exact sf_ot (isOT_add ha rfl)
  have ho : isOT (Om (add a one)) = true := tw_ot (isOT_add ha rfl) 1
  have leaf : ρ.o (p+n) = Om (add a one) := by
    rw [(hc _ h.len).1,oRhs,vs _ le_rfl,h.leaf,List.map_nil,sumN_nil]
    exact sf_ot ho
  have ht (s : T) (n : Nat) : tower s (Om s) n = psi s (tower s z n) z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [tower,ih];rfl
  have hy := (isOT_psi_iff.mp hg.ot).2.1
  have hy' : isOT (tower (add a one) (Om (add a one)) n) = true := by rw [ht];exact hy
  have hx := h.value hc (fun i hi => vs i hi.le) leaf hy'
  rw [ht] at hx
  have hr := adjacent hf h0 (by omega) (by
    intro i hi hi'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [e0_of_col (h.atCol k (by omega))];omega) hc hv ha
  rw [hr.2,hx,sumN_single hy]
  exact sf_ot (hg.valid ha)

#print axioms straight
end Ytosk.Inverse.Index
