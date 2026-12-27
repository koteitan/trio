import Inverse.VaultBumpTest

/-! # Reading a copied exponent through an earlier upgrade -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Carrier
open Bumps (top limit prefixOf steady)
open Socket.Path (quiet spine safe)


def visible (M : Mat) (g i : Nat) :=
  match (children M i).reverse with
  | [] => []
  | c::K => if c = g ∧ isUpg M g = true ∧ topped M g = true then K else c::K

def check (M : Mat) (g j : Nat) (π : Nat → Bool) (ρ : Valn) (i : Nat) :=
  if π i then
    match visible M g i with
    | [] => false
    | c::K =>
      decide (c ≤ j) && π c && quiet π K.reverse && K.all (fun k => decide (k < j)) &&
      decide (col M c ≠ bump M i) && !(isUpg M c && topped M c) &&
      frame (ρ.v i) (sumN (K.reverse.map (cnt M ρ i))) (ρ.o c) (ρ.o i)
  else true

structure Route (M : Mat) (r g j : Nat) (π : Nat → Bool) : Prop extends Bumps.Base M r g j π where
  before : j < g
  reader : upg M j = some g
  nonzero : entry M 1 j ≠ 0
  zeroAt : entry M 2 j = 0
  empty : Ytosk.children M j = []
  same : Ytosk.par M 1 g = Ytosk.par M 1 j
  start : π 0 = true
  goal : (valuation M).o j = top (prefixOf (vOpt (valuation M) (Ytosk.par M 1 j)))
  drop : head (split (vOpt (valuation M) (Ytosk.par M 1 j)) limit).2 < psi z (natT 3) z
  rows : (List.range j).all (check M g j π (valuation M)) = true

namespace Route
variable (h : Route M r g j π) (hn : 2 ≤ n)
include h hn

theorem output :
    (valuation (copies M r 1 n)).o j = fs ((valuation M).o j) (natT (n+1)) := by
  have hs := h.standard_step n
  have hg := h.lt
  have hj := h.before
  have hl := h.len
  have hc := consistent hs.1 hs.2 g (h.inside hg)
  have hd := consistent hs.1 hs.2 j (h.inside h.lower)
  have ho := h.good.ot_o j (by omega)
  have he : vOpt (valuation (copies M r 1 n)) (Ytosk.par M 1 j) =
      vOpt (valuation M) (Ytosk.par M 1 j) := by
    cases hh : Ytosk.par M 1 j with
    | none => rfl
    | some k => exact h.subscript hn (par_lt _ _ _ _ hh)
  rw [h.goal] at ho ⊢
  have hh (y) (i) (hi : i < r) : entry (copies M r 1 n) y i = entry M y i :=
    entry_pre0 h.len (by omega) y (by omega)
  have hp (i) (hi : i < r) : Ytosk.par (copies M r 1 n) 1 i = Ytosk.par M 1 i :=
    par1_pre0 h.len h.pos h.par (by omega) hi
  have hv : last ((valuation (copies M r 1 n)).v g) = psi z (natT (n+1)) z := by
    rw [hc.2,vRhs,hh _ _ hg,if_neg h.first,hh _ _ hg,if_neg h.second,hp _ hg,
      h.same,he,h.exponent hn,Bumps.value ho h.drop hn,last_app _ (by simp)]
    rfl
  have hu : upg (copies M r 1 n) j = some g :=
    (upg_pre0 h.len h.pos h.par (by omega) (by omega : j+1 < r+1)).trans h.reader
  have hk : Ytosk.children (copies M r 1 n) j = [] :=
    (children_pre0 h.len h.pos h.par (by omega) h.lower (by rw [h.parent];simp [hj.ne'])).trans h.empty
  rw [hd.1,oRhs,hk,List.map_nil,hd.2,vRhs,hh _ _ h.lower,if_neg h.nonzero,
      hh _ _ h.lower,if_pos h.zeroAt,hp _ h.lower,he,hu]
  simp only [hv]
  have hw : omega (natT (n+1)) = psi z (natT (n+1)) z := by
    have hu' : natT (n+1) < wT := om_lt_om.mp (Normal.small_node n z)
    rw [Ytosk.omega.eq_def,if_pos (show lt (natT (n+1)) (psi z (psi one z z) z) = true from
      hu'.trans (by decide : wT < psi z (psi one z z) z))]
  rw [← hw]
  exact Bumps.compute ho h.drop hn

omit h hn in
theorem shape {K : List Nat} (he : visible M g i = K) :
    Ytosk.children M i = K.reverse ∨
      Ytosk.children M i = K.reverse ++ [g] ∧ ¬ Counted M i g := by
  unfold visible at he
  split at he
  · rename_i h'
    exact .inl (by simpa [← he] using congrArg List.reverse h')
  rename_i c l h'
  split at he
  · rename_i ht
    obtain ⟨rfl,hu,hv⟩ := ht
    exact .inr ⟨by simpa [← he] using congrArg List.reverse h',fun hx => hx.2 ⟨hu,hv⟩⟩
  exact .inl (by simpa [← he] using congrArg List.reverse h')

theorem trim (hi : i < j) (ρ : Valn) {K : List Nat} (he : visible M g i = K)
    (ho : isOT (sumN (K.reverse.map (cnt (copies M r 1 n) ρ i))) = true) :
    sumN ((Ytosk.children (copies M r 1 n) i).map (cnt (copies M r 1 n) ρ i)) =
      sumN (K.reverse.map (cnt (copies M r 1 n) ρ i)) := by
  have ht := hi.trans h.before
  have hp : Ytosk.par M 0 r ≠ some i := by rw [h.parent];simp [ht.ne']
  have hl := hi.trans h.lower
  rw [copies,children_pre0 h.len h.pos h.par (by omega) hl hp]
  rcases shape he with hk|⟨hk,hg⟩
  · rw [hk]
  have hx : ¬ Counted (copies M r 1 n) i g := mt (h.earlier hn hl h.lt).mp hg
  erw [hk,List.map_append,List.map_singleton,sumN_snoc,cnt_eq_ite,if_neg hx,add_z_right,sf_ot ho]
  rfl

theorem along (hi : i < j) (hπ : π i = true) :
    (valuation (copies M r 1 n)).o i = fs ((valuation M).o i) (natT (n+1)) := by
  suffices ∀ m i, j-i ≤ m → i < j → π i = true →
      (valuation (copies M r 1 n)).o i = fs ((valuation M).o i) (natT (n+1)) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp h.rows i (List.mem_range.mpr hi)
    rw [check,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i c K he
    have hk : c ∈ Ytosk.children M i := by
      rcases shape he with hk|⟨hk,_⟩ <;> simp [hk]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    have hg := h.lower
    have hlen := h.len
    have hs := h.standard_step n
    have heq : K.reverse.map (cnt (copies M r 1 n) (valuation (copies M r 1 n)) i) =
        K.reverse.map (cnt M (valuation M) i) := by
      apply List.map_congr_left
      intro k h'
      have hl' := of_decide_eq_true (List.all_eq_true.mp hl k (by simpa using h'))
      exact cnt_eq_of (h.earlier hn (hi.trans hg) (hl'.trans hg))
        (h.branch hn hl' (by simpa using List.all_eq_true.mp hq k h'))
    have hh := (h.earlier hn (hi.trans hg) (hj.trans_lt hg)).mpr
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩
    have hprev : (valuation (copies M r 1 n)).o c = fs ((valuation M).o c) (natT (n+1)) := by
      rcases hj.eq_or_lt with rfl|hj
      · exact h.output hn
      have := (mem_children hk).1
      exact ih c (by omega) hj hj'
    obtain ⟨harg,ho⟩ := through hf (h.good.ot_o i (by omega)) (n+1) (by omega)
    have hsum : sumN ((c::K).reverse.map (cnt (copies M r 1 n) (valuation (copies M r 1 n)) i)) =
        app (sumN (K.reverse.map (cnt M (valuation M) i))) (fs ((valuation M).o c) (natT (n+1))) := by
      rw [List.reverse_cons,List.map_append,heq,List.map_singleton,sumN_snoc,
        cnt,if_neg hh.1,if_neg hh.2,hprev,add_eq_app harg,sf_ot harg]
    rw [(consistent hs.1 hs.2 i (h.inside (hi.trans hg))).1,oRhs,h.subscript hn hi,
      h.trim hn hi _ he (by rw [hsum];exact harg),hsum,ho]

variable (ha : Atomic M)
include ha

theorem exact_fs : evaluate (expand M n) = fs (evaluate M) (natT (n+1)) := by
  have hs := h.standard_step n
  have hnM : Atomic (copies M r 1 n) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl (Nat.ne_of_gt (h.higher.trans h.lower))) hi hl⟩
  rw [h.step,Weak.atomic_root hnM hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  exact h.along hn h.higher h.start

omit hn in
theorem covers (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o 0 (List.length_pos_iff.mpr ha.1)
  refine ⟨ho,fun i => ⟨i+2,le_rfl,?_⟩⟩
  rw [h.exact_fs (by omega : 2 ≤ i+2) ha]
  exact ⟨(Nested.increasing hc (by omega : i < i+2+1)).le,(Normal.omega_ot ho hc _).2⟩

#print axioms exact_fs
#print axioms output
end Route

end Carrier
end Ytosk.Inverse.Horizontal
