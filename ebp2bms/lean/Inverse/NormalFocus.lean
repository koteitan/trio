import Inverse.NormalSequence

/-! # Locating the final active node, including the no-skipping condition on finite indices -/
namespace Ytosk.Inverse.Normal
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
variable {a x y v b w u t : T} {r k d e i n s q : Nat} {A B C L R M N P : Mat} {D : trio.State}

theorem Branch.climb_to (h : Branch k a i A e y)
    (hi : i = d+1) (he : N.take (P ++ block s d A).length = P ++ block s d A)
    (hd : entry N 0 (P ++ block s d A).length = e)
    (hn : (P ++ block s d A).length < n)
    (hp : ∀ m > P.length, climb (par N 0) (fun j => decide (entry N 1 j < k+1))
        m (some P.length) = some q) :
    climb (par N 0) (fun j => decide (entry N 1 j < k+1))
      n (par N 0 (P ++ block s d A).length) = some q := by
  induction h generalizing P d s with
  | @leaf a x b i L hr hf =>
    subst i
    obtain ⟨_,hw⟩ := hr.positive
    rw [block,(parent_zero hw he hd).1]
    exact hp n (by simp [block] at hn;omega)
  | @up a x b y i e r L R hr h hl hf ih =>
    subst i
    have he' : P ++ block s d (L ++ (d+1,r+1,0)::R) =
        (P ++ block s d L) ++ block r (d+1) R := by simp [block]
    rw [he'] at he hd hn ⊢
    apply ih rfl he hd hn
    intro m hm
    have hc : col N (P ++ block s d L).length = (d+1,r+1,0) := by
      rw [← col_take _ (by simp [block] :
        (P ++ block s d L).length < ((P ++ block s d L) ++ block r (d+1) R).length),he]
      exact Blocks.col_right _ (block r (d+1) R) 0
    obtain ⟨_,hw⟩ := hr.positive
    have hh := (parent_zero hw (front he) (e0_of_col hc)).1
    have hk : k < r+1 := by
      by_contra! he
      exact hl.not_ge (Strip.mono.monotone he)
    cases m with
    | zero => omega
    | succ m =>
      rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hc];omega),block,hh]
      exact hp _ (by simp [block] at hm;omega)

theorem Branch.level (h : Branch k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) : k ≤ s+1 := by
  by_contra! hl
  let N := P ++ block s d A ++ [(e,k+1,0)]
  have hn : standard N := by simpa [N,block] using hs
  have hi := (sInvX_std' hn.1).resolve_left hn.2
  have hc : col N (P ++ block s d A).length = (e,k+1,0) := Blocks.col_right _ [(e,k+1,0)] 0
  have hp : col N P.length = (d,s+1,0) := by
    rw [show N = P ++ (d,s+1,0)::(A ++ [(e,k+1,0)]) by simp [N,block]]
    exact Blocks.col_right _ ((d,s+1,0)::(A ++ [(e,k+1,0)])) 0
  have hh : par N 1 (P ++ block s d A).length = some P.length := by
    rw [par,e1_of_col hc]
    apply h.climb_to rfl List.take_left (e0_of_col hc) (Nat.lt_succ_self _)
    intro m hm
    cases m with
    | zero => omega
    | succ m => rw [climb,if_pos (by rw [decide_eq_true_eq,e1_of_col hp];omega)]
  have := pred_level hi hh
  rw [e1_of_col hp,e1_of_col hc] at this;omega

inductive Ending (s d : Nat) : Mat → T → Prop
  | empty : Ending s d [] z
  | branch {k e : Nat} {A : Mat} {y : T} : Branch k (idx s) (d+1) A e y → k < s+1 →
      Ending s d (A ++ [(e,k+1,0)]) y
  | active {M : Mat} {y : T} : Active s d (block s d M) y → Ending s d M y
  | changing {A M : Mat} {e : Nat} {x y : T} : Changing (idx s) (d+1) A e x y → Tree M x → M ≠ [] →
      col M (M.length-1) ≠ (0,0,0) → Ending s d (A ++ liftBy e M) y
  | tip {M : Mat} {y : T} : Tip s d M y → Ending s d M y
  | repeating {M : Mat} {y : T} : Repeating (idx s) (d+1) M y → Ending s d M y

theorem Branch.ending (h : Branch k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) :
    Ending s d (A ++ [(e,k+1,0)]) y := by
  rcases (h.level hs).eq_or_lt with rfl|hh
  · exact .active h.active
  exact .branch h hh

theorem Body.focus (h : Body (idx s) (d+1) M y) (hs : standard (P ++ block s d M)) :
    Ending s d M y := by
  induction M using (measure List.length).wf.induction generalizing P d s y with
  | h M ih =>
    obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,ho⟩ := h
    by_cases hm : N = []
    · subst N
      have hv : v = z := by rw [← ht.eval];rfl
      rw [hv,app_z_right,lift_nil,List.append_nil]
      rw [lift_nil,List.append_nil] at hs
      cases hr with
      | nil => exact .empty
      | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
        let Q := R ++ liftBy (d+1+1) M
        have hh : Body (idx r) (d+1+1) Q (app u v) := ⟨_,_,_,_,_,rfl,rfl,hg,ht,hot⟩
        have hn : standard ((P ++ block s d L) ++ block r (d+1) Q) := by
          simpa [block,Q] using hs
        have hu := ih Q (by change Q.length < ((L ++ (d+1,r+1,0)::Q) ++ liftBy (d+1) []).length; simp; omega) hh hn
        change Ending s d (L ++ block r (d+1) Q) (feed (idx s) b r (app u v))
        generalize hy : app u v = y' at hu hf ⊢
        clear hh hn
        unfold Q at hu ⊢
        generalize R ++ liftBy (d+1+1) M = Z at hu hs ⊢
        cases hu with
        | empty =>
          rw [hf.leaf]
          exact (Branch.leaf hp hf).ending hs
        | @branch k e A y' hb hk =>
          have h' := Branch.up hp hb (Strip.mono hk) hf
          rw [block,← List.cons_append,← List.append_assoc]
          apply h'.ending
          simpa [block,List.append_assoc] using hs
        | active ha => exact .active (ha.up hp hf)
        | changing hc ht hm hz =>
          rw [block,← List.cons_append,← List.append_assoc]
          exact .changing (hc.up hp hf) ht hm hz
        | tip htip => exact .repeating (htip.up hp hf)
        | repeating he => exact .repeating (he.up hp hf)
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact .tip (hr.tip ht ho hm hz)
    exact .changing (hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 ho) ht hm hz

#print axioms Body.focus
end Ytosk.Inverse.Normal
