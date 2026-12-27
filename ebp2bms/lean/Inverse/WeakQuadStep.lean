import Inverse.WeakQuadTail

/-! # Expansion through a countable suffix after the four-column block -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}

open Groups (slice slice_length slice_shift liftBy)
namespace Tail

open Low (Large val part_le val_lt val_le)

theorem part_ot (ht : Tree M x) : isOT (part (app threshold x)) = true := by
  have hl := val_lt_Om1 (Tower.val ht)
  have hx := ht.data.2.2.ot
  have ho : isOT (app threshold x) = true :=
    isOT_app_of (by decide) hx (fun q hq => by
      rw [show q = threshold from List.mem_singleton.mp hq]
      exact ((head_le_self _).trans hl.le).trans (by decide))
  refine isOT_psi_iff.mpr ⟨isOT_one,ho,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app,comps_nil_of_lt_Om hx hl,List.append_nil] at hq
  exact (comps_lt (by decide : isOT (part threshold) = true) _ hq).trans_le (le_app_self _ _)

def Below (b x : T) := ∀ y, y ≤ x → y < Low.val b (app threshold y)

theorem Below.of_le (h : x ≤ psi z b z) : Below b x := by
  intro y hy
  apply (hy.trans h).trans_lt
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by simp [part])⟩)

theorem Below.mono (h : Below b x) (hy : y ≤ x) : Below b y :=
  fun _ he => h _ (he.trans hy)

theorem mono (h : x < y) : app threshold x < app threshold y :=
  (app_lt_app_left_iff _).mpr h

theorem weak (h : x ≤ y) : app threshold x ≤ app threshold y :=
  h.elim (fun hl => (mono hl).le) (fun he => he ▸ le_rfl)

theorem ot (s : Base P b) (h : Large P (app threshold x)) (hl : threshold ≤ b)
    (ht : Tree M x) (hg : x < Low.val b (app threshold x)) : isOT (Low.val b (app threshold x)) = true := by
  have hh := s.tree.data.2.2.ot
  have hx := ht.data.2.2.ot
  have hv := val_lt_Om1 (Tower.val ht)
  have ha := isOT_app_of (isOT_arg hh) (part_ot ht) (s.ge h)
  have he : app threshold x < app b (part (app threshold x)) := by
    rcases hl.eq_or_lt with rfl|hl
    · exact mono (hv.trans_le (part_le _))
    exact (app_lt_of_lt hl (fun q hq =>
      ((head_le_self _).trans_lt hv).trans_le (s.large q hq))).trans_le (le_app_self _ _)
  refine isOT_psi_iff.mpr ⟨rfl,ha,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh _ hq).trans_le (le_app_self _ _)
  have hm : q = app threshold x ∨ q ∈ comps z (app threshold x) ∨ q = z := by
    simpa [part,comps,one,lt] using hq
  rcases hm with rfl|hm|rfl
  · exact he
  · rw [comps_app] at hm
    rcases List.mem_append.mp hm with h'|h'
    · exact (comps_lt (by decide : isOT (psi z threshold z) = true) _ h').trans_le
        (hl.trans (le_app_self _ _))
    cases x with
    | z => contradiction
    | psi a d c =>
      have hle := lt_of_le_of_lt (head_le_self _) hg
      change psi a d z < psi z (app b _) z at hle
      rcases psi_lt_psi.mp hle with h0 | ⟨rfl,h0⟩ | ⟨_,_,h0⟩
      · exact (not_lt_z _ h0).elim
      · exact (comps_tail_le hx (le_refl (psi z d z)) q h').trans_lt h0
      exact (not_lt_z _ h0).elim
  exact (z_le _).trans_lt he

def unit (M : Mat) := block ++ TRIO.shiftr01 2 0 M
theorem form (P M : Mat) : put P M = P ++ unit M := by
  rw [put,slice_shift,limit,List.append_assoc];rfl

def series (P M : Mat) (n : Nat) := P ++ (List.range n).flatMap (fun _ => unit M)

theorem series_succ (P M : Mat) (n : Nat) : series P M (n+1) = put (series P M n) M := by
  simp [series,form,List.range_succ,List.append_assoc]

theorem move (P : Mat) (h : Third.Moves M) (n : Nat) :
    expand (put P M) n = put P (expand M n) := by
  obtain ⟨h',e⟩ := h.graft_step (P := [])
  change expand (graft (limit P) (graft [] M)) n = graft (limit P) (graft [] (expand M n))
  rw [h'.graft_step.2,e]

theorem repeat_step (P M : Mat) (n : Nat) :
    expand (put P M ++ [(2,0,0)]) n = series P M n := by
  let R := put P M
  let N := R ++ [(2,0,0)]
  have hl : R.length = P.length+(unit M).length := by rw [show R = _ from form P M,List.length_append]
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (2,0,0) := Blocks.col_right R [(2,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hb : Block (unit M) := shape M
  have := hb.pos
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some P.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : P.length < R.length),
        show N.take R.length = R from List.take_left,show R = _ from form P M]
      exact (show entry (P ++ unit M) 0 (P.length+0) < 2 by
        rw [Blocks.ent_right,e0_of_col hb.head];decide)
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left,show R = _ from form P M]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    rw [Blocks.ent_right];exact hb.rest j (by omega) (by omega)
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take P.length = P := by simp [N,R,form,List.append_assoc]
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',show N.length-1-P.length = (unit M).length by omega,TRIO.gcopies,series]
  have hd (j : Nat) : TRIO.gcopy N P.length (unit M).length 0 0 j = unit M := by
    unfold N R; rw [form]; exact Low.same_copy P _ _
  simp only [hd]

theorem duplicate (P : Mat) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (put P M) n = series P (expand M 1) n := by
  have := List.length_pos_iff.mpr hm
  have hc : M[M.length-1] = (0,0,0) := by
    simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
  have hd : M = expand M 1 ++ [(0,0,0)] := by
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,
      List.take_length]
  have he : put P M = put P (expand M 1) ++ [(2,0,0)] := by
    conv_lhs => rw [hd]
    simp [form,unit,TRIO.shiftr01,List.append_assoc]
  rw [he,repeat_step]


#print axioms ot
#print axioms duplicate
end Tail
end Quad
end Ytosk.Inverse.Weak
