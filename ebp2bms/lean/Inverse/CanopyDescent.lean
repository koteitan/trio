import Inverse.CanopyOrder
import Inverse.IndexDescent

/-! # The values of all expansions, including copy count zero -/
namespace Ytosk.Inverse.Canopy
open T Forest Graft
open Stack (Tree Roots)
open Mountain (Cargo repeated)
open Normal (omega_ot)
open Principal (standard)
open Groups (liftBy)
open Grove.Diagonal (Sorted)
variable {D : trio.State} {S : Cargo} {x y : T} {M N : Mat}

structure Steps (M : Mat) : Prop where
  valid : ∀ n, isOT (evaluate (expand M n)) = true
  increasing : StrictMono (fun n => evaluate (expand M n))
  lower : ∀ n, evaluate (expand M n) < evaluate M
  covers : Remaining.At M

theorem Good.evaluate_eq (h : Good S) (hs : standard (trunk S)) :
    evaluate (trunk S) = target S := by
  by_cases hn : S = []
  · subst S; rfl
  exact h.val hn hs

theorem successor_steps (h : Good (S ++ [(M,x)])) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (hs : standard (trunk (S ++ [(M,x)]))) :
    Steps (trunk (S ++ [(M,x)])) := by
  let A := trunk (S ++ [(M,x)])
  let t := target (S ++ [(M,x)])
  have ha : evaluate A = t := h.evaluate_eq hs
  have hv (n : Nat) : standard (expand A n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  obtain ⟨hc,hf⟩ := repeat_fs S ht hm hz
  have he : evaluate (expand A 0) = fs t (natT 0) := by
    have hh : expand A 0 = trunk S := by
      unfold A;rw [repeat_step S ht hm hz];simp [repeated]
    have he' : fs t (natT 0) = target S := by
      unfold t;rw [hf];simp [repeated]
    rw [hh,he'];exact h.left.evaluate_eq (hh ▸ hv 0)
  have hb (n : Nat) : isOT (evaluate (expand A (n+1))) = true ∧
      fs t (natT n) < evaluate (expand A (n+1)) ∧
      evaluate (expand A (n+1)) ≤ fs t (natT (n+1)) := by
    obtain ⟨v,hh,hl,hu⟩ := successor_window h ht hm hz n
    have hr := hh.roots (hv (n+1))
    rw [show evaluate (expand A (n+1)) = v from hr.value (hv _).1 (hv _).2]
    exact ⟨hr.ot,hl,hu⟩
  have hd (n : Nat) : evaluate (expand A n) ≤ fs t (natT n) := by
    cases n with
    | zero => exact he.le
    | succ n => exact (hb n).2.2
  have hl (n : Nat) : evaluate (expand A n) < evaluate A := by
    rw [ha];exact (hd n).trans_lt (omega_ot h.root hc n).2
  refine ⟨?_,strictMono_nat_of_lt_succ (fun n => (hd n).trans_lt (hb n).2.1),hl,?_⟩
  · rintro (_|n)
    · change isOT (evaluate (expand A 0)) = true
      rw [he];exact (omega_ot h.root hc 0).1
    exact (hb n).1
  refine ⟨by rw [h.evaluate_eq hs];exact h.root,fun k => ⟨k+2,le_rfl,?_,hl _⟩⟩
  change fs (evaluate A) _ ≤ _
  rw [ha]
  exact ((Nested.increasing hc (Nat.lt_succ_self k)).trans (hb (k+1)).2.1).le

def carry (S : Cargo) (x : T) := psi z (app (total S) (fruit x)) z

theorem carry_mono (S : Cargo) : StrictMono (carry S) :=
  fun _ _ h => wrap_lt _ (fruit_mono h)

theorem changed (hp : Positive S) (hb : Below (S ++ [(M,x)])) (hd : Sorted (S ++ [(M,x)]))
    (ht : Tree N y) (hn : N ≠ []) (hl : y < x) : Good (S ++ [(N,y)]) := by
  apply good (hp.snoc ht hn)
  · intro p h
    rcases List.mem_append.mp h with h|h
    · exact hb _ (List.mem_append_left _ h)
    rw [List.mem_singleton.mp h]
    exact hl.trans (hb _ (List.mem_append_right _ List.mem_cons_self))
  rw [Sorted,List.pairwise_append] at hd ⊢
  refine ⟨hd.1,by simp,?_⟩
  intro p h q hq
  rw [List.mem_singleton.mp hq]
  exact hl.le.trans (hd.2.2 p h _ List.mem_cons_self)

theorem limit_steps (hp : Positive (S ++ [(M,x)])) (hb : Below (S ++ [(M,x)]))
    (hd : Sorted (S ++ [(M,x)])) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0)) (hs : standard (trunk (S ++ [(M,x)]))) :
    Steps (trunk (S ++ [(M,x)])) := by
  let A := trunk (S ++ [(M,x)])
  let f (n : Nat) := evaluate (expand M n)
  let v (n : Nat) := evaluate (expand A n)
  have hg := good hp hb hd
  have ha : evaluate A = carry S x := (hg.evaluate_eq hs).trans (target_eq S M x)
  have hs' (i : Nat) : standard (expand A i) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have he (i : Nat) : expand A i = trunk (S ++ [(expand M i,f i)]) := by
    unfold A
    rw [end_eq,end_eq,piece_eq,piece_eq,← List.append_assoc,← List.append_assoc]
    exact (Woods.move 1 _ (M:=M) (Peel.move ht.cut.last hm hz) i).2
  have inc : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (Woods.tree_lt (D:=trio.step ht.cut.last i) (E:=trio.step ht.cut.last (i+1))
      (ht.child hm i).1 (ht.child hm (i+1)).1).mp (Groups.strict_steps hm hz i)
  have hn (n : Nat) : expand M (n+1) ≠ [] := by
    intro hh
    have hv := inc (Nat.lt_succ_self n)
    unfold f at hv
    rw [hh] at hv
    exact not_lt_z _ hv
  have hu (n : Nat) (hh : expand M n ≠ []) :
      v n = carry S (f n) ∧ isOT (v n) = true := by
    have h := changed hp.left hb hd (ht.child hm n).1 hh (ht.child hm n).2
    unfold v
    rw [he,h.evaluate_eq (he n ▸ hs' n)]
    exact ⟨target_eq _ _ _,h.root⟩
  have hz' : v 0 ≤ carry S (f 0) ∧ isOT (v 0) = true := by
    by_cases hn' : expand M 0 = []
    · have hh : expand A 0 = branch S 0 := by
        rw [he,hn',trunk,entries_app,entries_cons,show entries 1 0 [] = [] from rfl,List.append_nil]
        rfl
      have hv := hg.left.branch_roots 0 (hh ▸ hs' 0)
      unfold v
      rw [hh,hv.value (hh ▸ (hs' 0).1) (hh ▸ (hs' 0).2)]
      exact ⟨(wrap_lt (total S) ((show Ramp.prior 0 < fruit z by decide).trans_le
        (fruit_mono.monotone (z_le (f 0))))).le,hv.ot⟩
    exact ⟨(hu 0 hn').1.le,(hu 0 hn').2⟩
  have hle (i : Nat) : v i ≤ carry S (f i) := by
    cases i with
    | zero => exact hz'.1
    | succ i => exact (hu _ (hn i)).1.le
  have hlt (i : Nat) : v i < evaluate A := by
    rw [ha];exact (hle i).trans_lt (carry_mono _ (ht.child hm i).2)
  refine ⟨?_,strictMono_nat_of_lt_succ (fun i => (hle i).trans_lt
    ((carry_mono S (inc (Nat.lt_succ_self i))).trans_eq (hu _ (hn i)).1.symm)),hlt,?_⟩
  · rintro (_|i)
    · exact hz'.2
    exact (hu _ (hn i)).2
  refine ⟨by rw [hg.evaluate_eq hs];exact hg.root,fun k => ?_⟩
  have hh : Remaining.At M := Stack.bounds ht.cut (A:=ht.cut.last) .refl hm
  obtain ⟨n,hk,hx,_⟩ := hh.2 k
  rw [ht.eval] at hx
  refine ⟨n,hk,?_,hlt n⟩
  cases n with
  | zero => omega
  | succ n =>
    change fs _ _ ≤ v (n+1)
    rw [hg.evaluate_eq hs,(limit_fs S M (Tower.limit_cof ht hm hz).2).2,
      target_eq,(hu _ (hn n)).1]
    exact (carry_mono S).monotone hx

theorem steps (hp : Positive S) (hb : Below S) (hd : Sorted S) (hn : S ≠ []) :
    Steps (trunk S) := by
  have hs := (assembled hp hb hd hn).1
  induction S using List.reverseRecOn with
  | nil => contradiction
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := hp _ (List.mem_append_right _ List.mem_cons_self)
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact successor_steps (good hp hb hd) ht hm hz hs
    exact limit_steps hp hb hd ht hm hz hs

theorem converted_steps (h : convert? x = some M) : Steps M := by
  obtain ⟨L,hl,rfl,rfl⟩ := convert_iff.mp h
  exact steps hl.data.1 hl.data.2.1 hl.data.2.2 (by simpa [pairs] using hl.1)

#print axioms converted_steps
end Ytosk.Inverse.Canopy
