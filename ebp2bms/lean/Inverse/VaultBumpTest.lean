import Inverse.VaultBumpCopy
import Inverse.VaultStrideCases

/-! # Exact translation for every repetition of a bump leaf -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}

namespace Bumps
open Socket.Path (quiet spine safe)


namespace Route
variable (h : Route M r g π) (hn : 2 ≤ n)
include h hn

theorem along (hi : i < g) (hπ : π i = true) :
    (valuation (copies M r 1 n)).o i = fs ((valuation M).o i) (natT (n+1)) := by
  suffices ∀ m i, g-i ≤ m → i < g → π i = true →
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
    rename_i j K he
    have hk : Ytosk.children M i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    have hg := h.lt
    have hlen := h.len
    have hs := h.standard_step n
    have hch : Ytosk.children (copies M r 1 n) i = Ytosk.children M i :=
      children_pre0 h.len h.pos h.par (by omega) (by omega) (by rw [h.parent];simp [hi.ne'])
    have heq : K.reverse.map (cnt (copies M r 1 n) (valuation (copies M r 1 n)) i) =
        K.reverse.map (cnt M (valuation M) i) := by
      apply List.map_congr_left
      intro k h'
      have hl' := of_decide_eq_true (List.all_eq_true.mp hl k (by simpa using h'))
      exact cnt_eq_of (h.earlier hn (hi.trans hg) (hl'.trans hg))
        (h.branch hn hl' (by simpa using List.all_eq_true.mp hq k h'))
    have hh := (h.earlier hn (hi.trans hg) (hj.trans_lt hg)).mpr
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩
    have hprev : (valuation (copies M r 1 n)).o j = fs ((valuation M).o j) (natT (n+1)) := by
      rcases hj.eq_or_lt with rfl|hj
      · exact h.output hn
      have := (mem_children (show j ∈ Ytosk.children M i by simp [hk])).1
      exact ih j (by omega) hj hj'
    obtain ⟨harg,ho⟩ := through hf (h.good.ot_o i (by omega)) (n+1) (by omega)
    rw [(consistent hs.1 hs.2 i (h.inside (hi.trans hg))).1,oRhs,h.subscript hn hi,
      hch,hk,List.map_append,heq,List.map_singleton,sumN_snoc,
      cnt,if_neg hh.1,if_neg hh.2,hprev,add_eq_app harg,sf_ot harg,ho]

variable (ha : Atomic M)
include ha

theorem exact_fs : evaluate (expand M n) = fs (evaluate M) (natT (n+1)) := by
  have hs := h.standard_step n
  have hnM : Atomic (copies M r 1 n) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl (Nat.ne_of_gt (h.higher.trans h.lt))) hi hl⟩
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
end Route

def accepts (M : Mat) (r g : Nat) (π : Nat → Bool) :=
  let ρ := valuation M
  let v := vOpt ρ (par M 1 g)
  decide (r+1+1 = M.length) && decide (par M 0 (r+1) = some r) &&
    decide (entry M 1 (r+1) = 0) && good M ρ && decide (0 < g) &&
    decide (par M 0 r = some g) && decide (entry M 1 g ≠ 0) && decide (entry M 2 g ≠ 0) &&
    decide (col M r = bump M g) && decide (children M g = [r]) && decide (children M r = [r+1]) &&
    steady M π g && (List.range M.length).all (fun i => decide (g ≤ i → π i = true)) &&
    π 0 && decide (ρ.o g = top (prefixOf v)) && lt (head (split v limit).2) (psi z (natT 3) z) &&
    (List.range g).all (check M g π ρ) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let r := M.length - 2
  match par M 0 r with
  | none => false
  | some g => accepts M r g (spine M)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r g π = true) :
    Remaining.At M ∧ ∀ n, 2 ≤ n → evaluate (expand M n) = fs (evaluate M) (natT (n+1)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hz⟩,hg⟩,hh⟩,hr⟩,h₁⟩,h₂⟩,hb⟩,hk⟩,hj⟩,hf⟩,ht⟩,h₀⟩,ho⟩,hd⟩,hw⟩,hc⟩ := h
  have hm : Route M r g π :=
    ⟨⟨⟨hs,hl,by decide,hp,hz,good_of hg⟩,hh,le_rfl,hr,h₁,h₂,hb,hk,hj,hf,
      fun i hi h' => of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_range.mpr h')) hi⟩,h₀,ho,hd,hw⟩
  exact ⟨hm.covers ha hc,fun _ hn => hm.exact_fs hn ha⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  exact (sound hs ha h).1

#print axioms sound

end Bumps
end Ytosk.Inverse.Horizontal
