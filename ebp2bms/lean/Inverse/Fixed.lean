import Inverse.Path

/-! # Fixed points of ordinal exponentiation in a single tree without a (100) column -/
namespace Ytosk.Inverse.Fixed
open T Relation Forest Limit
open Stack (Tree)

variable {M : Mat} {x y : T} {n i : Nat}

/-- A weak invariant that needs no well-formedness of intermediate arguments. -/
def Tail : T → Prop
  | z => True
  | psi s _ z => s ≠ z
  | psi _ _ t => Tail t

theorem add_tail : ∀ (x : T) {y : T}, y ≠ z → Tail y → Tail (add x y)
  | z,_,_,h => h
  | psi a b c,psi d e f,_,h => by
    rw [add_psi_psi]
    split
    · exact h
    have ih := add_tail c (show psi d e f ≠ z by simp) h
    have hn : add c (psi d e f) ≠ z := by cases c <;> simp [add]; split <;> simp
    generalize add c (psi d e f) = t at *
    cases t with
    | z => contradiction
    | psi => exact ih

theorem cut_tail (s : T) : ∀ y : T, Tail (cut (add s one) y)
  | z => trivial
  | psi a b c => by
    have ih := cut_tail s c
    rw [cut]
    by_cases he : cut (add s one) c = z
    · rw [he]
      split
      · trivial
      rename_i h
      show a ≠ z
      intro ha
      apply h
      refine ⟨rfl,psi_lt_psi.mpr (.inl ?_)⟩
      rw [ha]
      cases s with
      | z => exact z_lt_psi _ _ _
      | psi d e f => rw [one,add_psi_psi]; split <;> exact z_lt_psi _ _ _
    rw [if_neg (fun h => he h.1)]
    generalize cut (add s one) c = t at *
    cases t with
    | z => contradiction
    | psi => exact ih

theorem replace_tail {s : T} (hs : s ≠ z) (y : T) : Tail (H s y) := by
  unfold H
  rw [sub]
  split
  · exact add_tail _ (by simp) hs
  rw [sub,add_z_right]; exact cut_tail _ _

theorem sp_tail : ∀ {c b : T}, High c → Tail b → Tail (spArg z b c)
  | z,_,_,hb => hb
  | psi s y c,b,hc,_ => by
    obtain ⟨hs,hr⟩ := high_psi.mp hc
    rw [spArg_cons]
    apply sp_tail hr
    unfold step
    split
    · exact replace_tail hs y
    exact add_tail _ (by simp) hs

theorem split_tail : ∀ {x : T}, isOT x = true → Tail x →
    (x ≠ z → Om one ≤ head x) ∧ split x (Om one) = (x,z)
  | z,_,_ => ⟨by simp,rfl⟩
  | psi a b c,ho,ht => by
    have he : Om one ≤ psi a b z := by
      cases c with
      | z => exact le_of_not_gt (fun h => ht (lt_one_iff.mp ((lt_om_iff.mp h).resolve_left (by simp))))
      | psi d e f =>
        exact ((split_tail (isOT_rest ho) ht).1 (by simp)).trans (isOT_psi_iff.mp ho).2.2.2.1
    refine ⟨fun _ => he,?_⟩
    have hc : Tail c := by cases c with
      | z => trivial
      | psi => exact ht
    rw [split,if_neg (by exact he.not_gt),(split_tail (isOT_rest ho) hc).2]

theorem fixed {b : T} (ho : isOT (psi z b z) = true) (ht : Tail b) (hp : one < psi z b z) :
    omega (psi z b z) = psi z b z := by
  have hn : b ≠ z := by rintro rfl; exact lt_irrefl' one hp
  obtain ⟨hh,hs⟩ := split_tail (isOT_arg ho) ht
  have he : ¬ psi z b z < E0 :=
    fun h => ((hh hn).trans (head_le_self _)).not_gt (lt_E0_iff.mp h).2
  rw [omega_big ho he]
  change split b (psi (succ z) z z) = (b,z) at hs
  rw [hs]; simp

theorem high {ρ : Valn} (hs : SInvX M) (hf : Free M) (hc : Cons M ρ) :
    High (sumN ((children M 0).map (cnt M ρ 0))) := by
  apply high_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have hl := (mem_children hi).2
  have he : entry M 1 i ≠ 0 := by
    intro hz
    have h0 := hs.r0p _ _ (mem_children_iff.mp hi).2
    rw [hs.e00] at h0
    apply hf i hl
    rw [col_eq_entries,h0,hz,hs.r12 i hz]
  have ho : High (ρ.o i) := by
    rw [(hc _ hl).1,oRhs]
    exact high_sf (high_psi.mpr ⟨v_ne_z_of_e1 hc hl he,by simp [High,summands]⟩)
  unfold cnt
  split_ifs <;> first | exact ho | simp [High,summands]

theorem raw (ha : Atomic M) (hf : Free M) (ht : Tree M x) :
    ∃ b, x = psi z b z ∧ Tail b := by
  have hs := Tower.inv ht
  have hc := consistent ht.data.1 ht.data.2.1
  have hh := high_sf (high hs hf hc)
  have hr := Snoc.raw_root ha ht
  rw [(hc 0 (List.length_pos_iff.mpr ha.1)).1,oRhs,(hc 0 (List.length_pos_iff.mpr ha.1)).2,
    vRhs,if_pos (hs.r01 _ hs.e00),sf,sf,sp_eq_spArg,add_z_right] at hr
  exact ⟨_,hr.symm,sp_tail hh trivial⟩


structure Large (M : Mat) : Prop where
  atomic : Atomic M
  free : Free M
  length : 2 ≤ M.length

structure Regular (M : Mat) : Prop extends Large M where
  final : col M (M.length-1) ≠ (1,1,0)

theorem Large.last (h : Large M) : col M (M.length-1) ≠ (0,0,0) := by
  have := h.length
  exact fun e => (h.atomic.2 (M.length-1) (by omega) (by omega)).ne' (e0_of_col e)

theorem Large.pos (h : Large M) (ht : Tree M x) : one < x := by
  have hh := ht.child h.atomic.1 1
  have hn : expand M 1 ≠ [] := by rw [expand_one]; exact (h.atomic.take h.length).1
  exact (one_le_of_ne_z ((z_le _).trans_lt (hh.1.child hn 0).2).ne').trans_lt hh.2

theorem Large.fixed (h : Large M) (ht : Tree M x) : omega x = x := by
  obtain ⟨b,rfl,hb⟩ := raw h.atomic h.free ht
  exact Fixed.fixed ht.data.2.2.ot hb (h.pos ht)

theorem Large.moves (h : Large M) (hs : SInvX M) : Third.Moves M :=
  ⟨h.length,parLast_of hs.e00 hs.r01 hs.r12 h.last⟩

theorem Large.grow (h : Large M) (hs : SInvX M) (hn : 2 ≤ n) :
    M.length ≤ (expand M n).length ∧ Atomic (expand M n) := by
  have hi := h.length
  obtain ⟨r,hr⟩ := (h.moves hs).2
  have hp := par_lt _ _ _ _ hr
  have hl : r+(M.length-1-r)+1 = M.length := by omega
  have hx := h.atomic.2 (M.length-1) (by omega) (by omega)
  have hz : ¬ (TRIO.entry M 0 (M.length-1) = 0 ∧ TRIO.entry M 1 (M.length-1) = 0 ∧
      TRIO.entry M 2 (M.length-1) = 0) := by rw [← entry_eq]; omega
  rw [expand_eq_gexp _ _ hi hz hr]
  constructor
  · rw [TRIO.gexp_length hl]
    have := Nat.mul_le_mul_right (M.length-1-r) hn
    omega
  refine ⟨List.length_pos_iff.mp ?_,fun i hp' hb => positive h.atomic hl ?_ hp' hb⟩
  · rw [TRIO.gexp_length hl]
    have := Nat.mul_le_mul_right (M.length-1-r) hn
    omega
  by_cases he : r = 0
  · subst r
    right
    have ht : 0 < TRIO.srow M (M.length-1) := by
      by_contra! hh
      have ht : TRIO.srow M (M.length-1) = 0 := by omega
      rw [ht] at hr
      have hv := hs.r0p _ _ hr
      rw [hs.e00] at hv
      apply h.free _ (by omega : M.length-1 < M.length)
      rw [col_eq_entries,hv]
      unfold TRIO.srow at ht
      simp only [← entry_eq] at ht
      split_ifs at ht; simp; omega
    rw [if_pos ht,← entry_eq,← entry_eq,hs.e00]; omega
  exact .inl he

theorem Regular.child (h : Regular M) (hs : SInvX M) (hn : 2 ≤ n) :
    Large (expand M n) := by
  obtain ⟨hl,ha⟩ := h.grow hs hn
  refine ⟨ha,?_,h.length.trans hl⟩
  by_contra he
  unfold Free at he
  push Not at he
  obtain ⟨hi,hi'⟩ := Nat.find_spec he
  have hp : 0 < Nat.find he := by
    by_contra! hh
    have hv := e0_of_col hi'
    have := h.length
    rw [← entry_take _ _ (by omega : Nat.find he < M.length-1),
      expand_take_prefix _ h.length (by omega),entry_take _ _ (by omega : Nat.find he < M.length-1),
      show Nat.find he = 0 by omega,hs.e00] at hv
    contradiction
  have hh : First (expand M n) (Nat.find he) :=
    ⟨hp,hi,hi',fun j hj hj' => ⟨ha.2 j hj (by omega),
      fun e => Nat.find_min he hj' ⟨by omega,e⟩⟩⟩
  rcases hh.parent hs with ⟨hh',_⟩|hh'
  · exact h.free _ hh'.bound hh'.low
  apply h.final
  conv_lhs => rw [hh',Graft.diag_len,Nat.add_sub_cancel,Graft.lastcol]


open Markers
variable {k : Nat}

theorem growth (hx : isOT x = true) (hp : one < x) (hl : x < top k) : x < F k x := by
  obtain ⟨n,_,hn⟩ := Markers.cofinal hx hl 0
  clear hl
  induction n with
  | zero =>
    rcases lt_or_ge x w2 with he|he
    · refine he.trans (psi_lt_psi.mpr (.inr (.inl ⟨rfl,?_⟩)))
      exact (by decide : two < Om one).trans (psi_lt_psi.mpr (.inl (tw_ge _ hp)))
    rcases he.eq_or_lt with rfl|hh
    · exact grows k (Nat.lt_succ_self 0)
    exact hn.trans (F_lt k hh)
  | succ n ih =>
    rcases lt_or_ge x (seq k (n+1)) with he|he
    · exact ih (Nat.zero_le _) he
    rcases he.eq_or_lt with rfl|hh
    · exact grows k (Nat.lt_succ_self _)
    exact hn.trans (F_lt k hh)

theorem Large.stable (h : Large M) (ht : Tree M x) (hl : x < top k) : Third.Stable k x := by
  have ho := ht.data.2.2.ot
  refine ⟨h.atomic.single ht,h.pos ht,h.fixed ht,?_⟩
  have hg := growth ho (h.pos ht) hl
  obtain ⟨b,rfl,_⟩ := raw h.atomic h.free ht
  have hb : b < tw (psi z b z) (k+1) := by
    rcases psi_lt_psi.mp hg with h|⟨_,h⟩|⟨_,_,h⟩
    · exact (lt_irrefl' _ h).elim
    · exact h
    · exact (lt_irrefl' _ h).elim
  refine isOT_psi_iff.mpr ⟨rfl,tw_ot ho _,rfl,z_le _,
    tw_comps _ (z_lt_psi _ _ _) ?_⟩
  intro g hg
  simp [comps,lt_z_false] at hg
  rcases hg with rfl|hg
  · exact hb
  exact (comps_lt ho _ hg).trans hb

theorem Large.data (h : Large M) (ht : Tree M x) (hl : x < top k)
    (hs : Std (push k M)) (hn : push k M ≠ SRO) :
    (valuation (push k M)).o 0 = F k x ∧ Snoc.arg (push k M) = tw x (k+1) ∧
    evaluate (push k M) = F k x := by
  have hc := consistent hs hn
  have d := h.stable ht hl
  have hv (τ : Valn) (hc : Cons M τ) : τ.o 0 = x := by
    obtain ⟨r,hr⟩ := rk_std ht.data.1 ht.data.2.1
    have he := cons_unique hc (consistent ht.data.1 ht.data.2.1) hr
    exact (he _ (List.length_pos_iff.mpr h.atomic.1)).1.trans (Snoc.raw_root h.atomic ht)
  obtain ⟨ho,ha⟩ := Third.push_data h.atomic (Tower.inv ht) d hv hc
  have hm := atom hc (Graft.atomic (chunk_atom k)) hs hn (by rw [ho]; exact d.outer)
  exact ⟨ho,ha,(hm.value hs hn).trans ho⟩

theorem continuous (hc : cof x = .omega) (k : Nat) (η : T) :
    fs (F k x) η = F k (fs x η) := by
  have he := Third.continuity hc (k+1)
  have hn : tw x (k+1) ≠ z := by rw [tw]; simp
  have hs : isSucc (tw x (k+1)) ≠ true := by
    intro hh
    have := cof_of_isSucc hh
    rw [he.1] at this; contradiction
  rw [F,fs,if_neg hn,if_neg hs,he.1]
  simp only [he.2]; rfl

theorem Regular.bound (h : Regular M) (ht : Tree M x) (hl : x < top k)
    (hs : Std (push k M)) (hn : push k M ≠ SRO) : Remaining.At (push k M) := by
  have hx := (h.data ht hl hs hn).2.2
  have ho := (h.stable ht hl).outer
  have hc := (Tower.limit_cof ht h.atomic.1 h.last).2
  have hi := Tower.inv ht
  refine ⟨hx.symm ▸ ho,?_⟩
  intro i
  have hf := fs_ot_lt ht.data.2.2.ot ⟨isOT_natT i,by rw [hc]; exact ⟨i,rfl⟩⟩
  have hh : fs x (natT i) < evaluate ht.cut.last.1 := by
    change _ < evaluate M; rw [ht.eval]; exact hf.2
  obtain ⟨n,hb⟩ := ht.cut.covers _ .refl _ hf.1 hh
  let l := max (i+2) n
  have hle : i+2 ≤ l := le_max_left _ _
  have he := Third.push_step k l (h.moves hi)
  have hs' := Std.exp l hs
  have hn' := expand_ne_SRO hs l
  rw [he] at hs' hn'
  have ht' := ht.child h.atomic.1 l
  have hd := (h.child hi (show 2 ≤ l by omega)).data ht'.1 (ht'.2.trans hl) hs' hn'
  refine ⟨l,hle,?_⟩
  rw [hx,he,hd.2.2,continuous hc]
  refine ⟨?_,F_lt k ht'.2⟩
  have hle' : fs x (natT i) ≤ evaluate (expand M l) := by
    exact hb.trans (ht'.1.cut.upper (A := trio.step ht.cut.last n)
      (expansion_reach ht.cut.last (show n ≤ l from le_max_right _ _)))
  exact hle'.elim (fun h => (F_lt _ h).le) (fun h => by rw [h])

theorem Regular.ready {D : trio.State} (h : Regular M) (ht : Tree M x) (hl : x < top k)
    (he : D.1 = push k M) (ih : Earlier D) : Snoc.Ready D.1 := by
  have hs := D.2
  rw [he] at hs
  have hd := h.data ht hl hs.1 hs.2
  refine ⟨certify ih ?_ ?_ ?_,?_⟩
  · rw [he]; exact Graft.atomic (chunk_atom _)
  · rw [he,hd.1]; exact (h.stable ht hl).outer
  · rw [he]; exact h.bound ht hl hs.1 hs.2
  · rw [he,hd.2.1]; exact tw_ot ht.data.2.2.ot _


#print axioms raw
#print axioms Large.fixed
#print axioms Regular.child
#print axioms Regular.bound
#print axioms Regular.ready
end Ytosk.Inverse.Fixed
