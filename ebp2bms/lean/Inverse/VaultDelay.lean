import Inverse.VaultLadderCases

/-! # The first visible copy can be absorbed by normalization -/
namespace Ytosk.Inverse.Horizontal
open T Relation Groups Forest
open Principal (standard)
open BMRank (rank Correct)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {M P N Q : Mat} {d e i j n p : Nat} {x y : T} {ρ : Valn} {D E : trio.State}

variable {r L m : Nat} {σ τ : Valn} {rk : Bool → Nat → Nat}

variable {a b c s t u v w : T} {π : Nat → Bool} {g k q : Nat}


namespace Delay

def loses (a b c t : T) :=
  (match c with
   | psi _ y z => decide (y ≠ z) && isSucc y
   | _ => false) &&
  decide (cof c = Cof.omega) && isOT (app b c) &&
  decide (t = psi a (app (spArg a (spArg a z b) (fs c (natT 1))) c) z)

theorem forward (h : loses a b c t = true) (ht : isOT t = true) (n : Nat) :
    isOT (app b (fs c (natT (n+1)))) = true ∧
    sf (psi a (app b (fs c (natT (n+1)))) z) = fs t (natT n) := by
  simp only [loses,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hc⟩,ho⟩,rfl⟩ := h
  have he : fs c (natT (n+1)) = app (fs c (natT 1)) (fs c (natT n)) := by
    split at hs
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
      simp only [fs,if_neg hs.1,if_pos hs.2,count_natT]
      simp [mulT]
    contradiction
  have hn : c ≠ z := by rintro rfl;contradiction
  have hh (v : T) : cof (app v c) = .omega := (cof_app v hn).trans hc
  have hv := (Normal.omega_ot ho (hh b) (n+1)).1
  rw [fs_app _ hn] at hv
  let P := spArg a (spArg a z b) (fs c (natT 1))
  have hu := Normal.omega_psi a (hh P) n
  have hf := (Normal.omega_ot ht hu.1 n).1
  rw [hu.2,fs_app _ hn] at hf ⊢
  refine ⟨hv,?_⟩
  rw [sf,sf_ot (isOT_sub ht),sf_ot hv,sf,add_z_right,sp_eq_spArg,spArg_app,he,spArg_app]
  change psi a (spArg a P _) z = _
  rw [← sp_eq_spArg,sp_fold _ _ hf]

open Socket.Path (quiet spine)

def test (M : Mat) (r : Nat) (π : Nat → Bool) (ρ : Valn) (i : Nat) :=
  if π i then
    match (children M i).reverse with
    | [] => false
    | j::K =>
      decide (j ≤ r) && π j && quiet π K.reverse && K.all (fun k => decide (k < r)) &&
      decide (col M j ≠ bump M i) && !(isUpg M j && topped M j) &&
      (if j = r then loses else frame) (ρ.v i) (sumN (K.reverse.map (cnt M ρ i))) (ρ.o j) (ρ.o i)
  else true

section
variable (h : Case M r L) (hn : 2 ≤ n) (hjx : 2 ≤ index M r L n)
include h

variable (ht : fixed M π = true) (hp : π (r+L) = true)
include ht hp hn hjx

theorem read {K : List Nat} (hi : i < r) (he : Ytosk.children M i = K ++ [j])
    (hj : j ≤ r) (hq : quiet π K = true) (hl : ∀ k ∈ K, k < r)
    (hc : Counted M i j)
    (hmid : (valuation (M.take (r+L))).o r = omid M r L (valuation M))
    (hprev : j < r → (valuation (copies M r L n)).o j = fs ((valuation M).o j) (natT (index M r L n-1)))
    (hf : (if j = r then loses else frame) ((valuation M).v i) (sumN (K.map (cnt M (valuation M) i)))
      ((valuation M).o j) ((valuation M).o i) = true) :
    (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n-1)) := by
  have hs := h.standard_step n
  have hlen := h.len
  rw [(consistent hs.1 hs.2 _ (h.inside hi)).1,oRhs,h.subscript hn ht hp hi]
  rcases hj.eq_or_lt with rfl|hj
  · rw [if_pos rfl] at hf
    obtain ⟨harg,ho⟩ := forward hf (h.good.ot_o i (by omega)) (index M j L n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ index M j L n),h.mid] at ho harg
    have hpar := (mem_children_iff.mp (show j ∈ Ytosk.children M i by simp [he])).2
    rw [h.children hn hpar he,List.map_append,h.left hn ht hp hi hq hl,
      h.repeated hn hpar hc hmid harg,ho]
  rw [if_neg hj.ne] at hf
  obtain ⟨harg,ho⟩ := through hf (h.good.ot_o i (by omega)) (index M r L n-1) (by omega)
  have hg : Ytosk.par M 0 r ≠ some i := by
    intro h'
    have hh : r ∈ Ytosk.children M i := mem_children_iff.mpr ⟨by omega,h'⟩
    rw [he,List.mem_append,List.mem_singleton] at hh
    exact hh.elim (fun he' => (lt_irrefl _ (hl r he'))) hj.ne'
  have hch : Ytosk.children (copies M r L n) i = Ytosk.children M i :=
    children_pre0 h.len h.pos h.par (by omega) hi hg
  have hh := (h.earlier hn hi hj).mpr hc
  rw [hch,he,List.map_append,h.left hn ht hp hi hq hl,List.map_singleton,sumN_snoc,
    cnt,if_neg hh.1,if_neg hh.2,hprev hj,add_eq_app harg,sf_ot harg,ho]


end
#print axioms forward

structure Path (M : Mat) (r L : Nat) (π : Nat → Bool) : Prop where
  equal : (valuation (M.take (r+L))).o r = omid M r L (valuation M)
  start : π 0 = true
  end_at : π (r+L) = true
  still : fixed M π = true
  pre : (List.range r).all (test M r π (valuation M)) = true

section
variable (h : Case M r L) (hn : 2 ≤ n)
include h

variable (ht : Path M r L π) (hjx : 2 ≤ index M r L n)
include ht hn hjx

theorem along (hi : i < r) (hπ : π i = true) :
    (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n-1)) := by
  suffices ∀ m i, r-i ≤ m → i < r → π i = true →
      (valuation (copies M r L n)).o i = fs ((valuation M).o i) (natT (index M r L n-1)) from
    this _ i le_rfl hi hπ
  intro m
  induction m with
  | zero => intros;omega
  | succ m ih =>
    intro i hm hi hπ
    have hh := List.all_eq_true.mp ht.pre i (List.mem_range.mpr hi)
    rw [test,if_pos hπ] at hh
    split at hh
    · contradiction
    rename_i j K he
    have hk : Ytosk.children M i = K.reverse ++ [j] := by simpa using congrArg List.reverse he
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at hh
    obtain ⟨⟨⟨⟨⟨⟨hj,hj'⟩,hq⟩,hl⟩,hb⟩,hu⟩,hf⟩ := hh
    apply read h hn hjx ht.still ht.end_at hi hk hj hq _
      ⟨hb,fun h' => hu (Bool.and_eq_true_iff.mpr h')⟩ ht.equal _ hf
    · intro k h'
      exact of_decide_eq_true (List.all_eq_true.mp hl _ (by simpa using h'))
    intro hjr
    have := (mem_children (show j ∈ Ytosk.children M i by simp [hk])).1
    exact ih j (by omega) hjr hj'

variable (ha : Atomic M) (hr : 0 < r)
include ha hr

theorem exact :
    evaluate (expand M n) = fs (evaluate M) (natT (index M r L n-1)) := by
  have hs := h.standard_step n
  have hnM : Atomic (copies M r L n) :=
    ⟨List.length_pos_iff.mp (by rw [h.length];omega),
      fun _ hi hl => positive ha h.len (.inl hr.ne') hi hl⟩
  rw [h.step,Weak.atomic_root hnM hs.1 hs.2,Weak.atomic_root ha h.std.1 h.std.2]
  exact along h hn ht hjx hr ht.start

omit hn hjx in
theorem covers (hc : cof (evaluate M) = .omega) : Remaining.At M := by
  have ho : isOT (evaluate M) = true := by
    rw [Weak.atomic_root ha h.std.1 h.std.2]
    exact h.good.ot_o 0 (List.length_pos_iff.mpr ha.1)
  refine ⟨ho,fun i => ⟨i+3,by omega,?_⟩⟩
  have hh : i+2 ≤ index M r L (i+3) := by unfold index;split <;> omega
  rw [exact h (by omega : 2 ≤ i+3) ht (by omega) ha hr]
  exact ⟨(Nested.increasing hc (by omega : i < index M r L (i+3)-1)).le,
    (Normal.omega_ot ho hc _).2⟩

#print axioms exact
#print axioms covers
end

def accepts (M : Mat) (r L : Nat) :=
  decide (r+L+1 = M.length) && decide (0 < L) &&
  decide (par M 0 (r+L) = some r) && decide (entry M 1 (r+L) = 0) &&
  good M (valuation M) && decide (0 < r) &&
  same M r L && spine M 0 && spine M (r+L) && fixed M (spine M) &&
  (List.range r).all (test M r (spine M) (valuation M)) && decide (cof (evaluate M) = Cof.omega)

def found (M : Mat) :=
  let p := M.length-1
  match par M 0 p with
  | none => false
  | some r => accepts M r (p-r)

theorem sound (hs : standard M) (ha : Atomic M) (h : accepts M r L = true) :
    Remaining.At M ∧ ∀ n, 2 ≤ n → 2 ≤ index M r L n →
      evaluate (expand M n) = fs (evaluate M) (natT (index M r L n-1)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl,hp⟩,hr⟩,hz⟩,hg⟩,hn⟩,he⟩,h₀⟩,ht⟩,hf⟩,hc⟩,ho⟩ := h
  have hM : Case M r L := ⟨hs,hl,hp,hr,hz,good_of hg⟩
  have hP : Path M r L (spine M) := ⟨of_decide_eq_true he,h₀,ht,hf,hc⟩
  exact ⟨covers hM hP ha hn ho,fun _ h' hjx => exact hM h' hP hjx ha hn⟩

theorem found_sound (hs : standard M) (ha : Atomic M) (h : found M = true) :
    Remaining.At M := by
  unfold found at h
  dsimp only at h
  split at h
  · contradiction
  exact (sound hs ha h).1

#print axioms found_sound

end Delay
end Ytosk.Inverse.Horizontal
