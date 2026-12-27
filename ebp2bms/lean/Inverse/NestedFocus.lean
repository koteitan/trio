import Inverse.NestedEnd

/-! # Classifying the last column through nested markers -/
namespace Ytosk.Inverse.Nested
open T Levels Forest
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | tag {S : Cargo} : Bundle g S → Ending g s d (row (d+1) (s+1) S ++ [(d+1,s+2,1)]) (app (weight S) Lift.W)
  | wall {M : Mat} {y : T} : Wall g (idx s) (d+1) M y → Ending g s d M y
  | empty : Ending g s d [] z
  | branch {k e : Nat} {A : Mat} {y : T} : Branch g k (idx s) (d+1) A e y → k < s+1 →
      Ending g s d (A ++ [(e,k+1,0)]) y
  | active {M : Mat} {y : T} : Active g s d (block s d M) y → Ending g s d M y
  | changing {A M : Mat} {e : Nat} {x y : T} : Changing g (idx s) (d+1) A e x y → Tree M x → M ≠ [] →
      col M (M.length-1) ≠ (0,0,0) → Ending g s d (A ++ liftBy e M) y
  | tip {M : Mat} {y : T} : Tip g s d M y → Ending g s d M y
  | repeating {M : Mat} {y : T} : Repeating g (idx s) (d+1) M y → Ending g s d M y

theorem Branch.ending (h : Branch g k (idx s) (d+1) A e y)
    (hs : standard (P ++ block s d (A ++ [(e,k+1,0)]))) :
    Ending g s d (A ++ [(e,k+1,0)]) y := by
  rcases (h.level hs).eq_or_lt with rfl|hh
  · exact .active h.active
  exact .branch h hh


theorem Branch.tag_ending (hs : Bundle g S) (h : Branch g 0 wT (d+2) A e y)
    (ho : isOT (app (weight S) (upper y)) = true) :
    Ending g s d (enclose s d S (A++[(e,1,0)])) (app (weight S) (upper y)) := by
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .branch (.tag hs h ho) (by omega)

theorem Ending.tag_up (hs : Bundle g S) (hp : Run g wT (d+2) L x b)
    (hh : Ending g 0 (d+2) M y) (hf : Edge wT x b 0 y)
    (ho : isOT (app (weight S) (upper (feed wT b 0 y))) = true) :
    Ending g s d (enclose s d S (L ++ block 0 (d+2) M)) (app (weight S) (upper (feed wT b 0 y))) := by
  cases hh with
  | tag ht => exact .wall ((ht.wall hp hf).tag hs ho)
  | wall hh => exact .wall ((hh.up hp hf).tag hs ho)
  | empty =>
    rw [hf.toLink.leaf] at ho ⊢
    exact (Branch.leaf hp hf).tag_ending hs ho
  | @branch k e A y hb hk =>
    obtain rfl : k = 0 := by omega
    have h' := Branch.up hp hb (Strip.mono hk) hf
    rw [block,← List.cons_append,← List.append_assoc]
    exact h'.tag_ending hs ho
  | active ha => exact .active (ha.tag hs hp hf ho)
  | changing hc ht hm hz =>
    rw [block,← List.cons_append,← List.append_assoc,enclose,← List.cons_append,← List.append_assoc]
    exact .changing ((hc.up hp hf).tag hs ho) ht hm hz
  | tip htip => exact .repeating ((htip.up hp hf).tag hs ho)
  | repeating he => exact .repeating ((he.up hp hf).tag hs ho)

def Below (g : T) (n : Nat) : Prop :=
  ∀ {M : Mat}, M.length < n → ∀ {P d s y}, Body g (idx s) (d+1) M y →
    standard (P ++ block s d M) → Ending g s d M y

theorem enclosed (hs : Bundle g S) (h : Body g wT (d+2) M y)
    (ho : isOT (app (weight S) (upper y)) = true)
    (hst : standard (P ++ block s d (enclose s d S M)))
    (ih : Below g (enclose s d S M).length) :
    Ending g s d (enclose s d S M) (app (weight S) (upper y)) := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  by_cases hm : N = []
  · subst N
    have he : v = z := by rw [← ht.eval];rfl
    rw [he,app_z_right] at ho ⊢
    rw [lift_nil,List.append_nil] at hst ih ⊢
    generalize heq : wT = a at hr
    cases hr with
    | nil | mark => exact (idx_ne _ heq.symm).elim
    | root | first => contradiction
    | sky => exact .tag hs
    | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
      subst a
      obtain rfl := hf.sky rfl
      let Q := R ++ liftBy (d+2+1) M
      have hn : standard ((P ++ block s d (enclose s d S L)) ++ block 0 (d+2) Q) := by
        simpa [block,Q,enclose] using hst
      have hu := ih (M := Q) (by simp [Q,enclose];omega) (.mk hg ht hot) hn
      exact hu.tag_up hs hp hf ho
  by_cases hz : col N (N.length-1) = (0,0,0)
  · exact .repeating (box_repeat hs hr ht hm hz hv ho)
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .changing ((hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 hv).tag hs ho) ht hm hz

theorem mark_ending (h : Bundle g S)
    (hst : standard (P ++ block s d (row (d+1) (s+1) S)))
    (ih : Below g (row (d+1) (s+1) S).length) :
    Ending g s d (row (d+1) (s+1) S) (weight S) := by
  induction S using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton S m _ =>
    obtain ⟨M,x⟩ := m
    have ht : Body g wT 0 M x := h.carry _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ot
    rw [Mountain.weight_snoc] at ho ⊢
    rw [Mountain.row_snoc] at hst ih ⊢
    exact enclosed h.left (ht.lift _) ho hst ih

theorem Body.focus (h : Body g (idx s) (d+1) M y) (hs : standard (P ++ block s d M)) :
    Ending g s d M y := by
  induction M using (measure List.length).wf.induction generalizing P d s y with
  | h M ih =>
    obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,ho⟩ := h.unpack
    by_cases hm : N = []
    · subst N
      have hv : v = z := by rw [← ht.eval];rfl
      rw [hv,app_z_right,lift_nil,List.append_nil]
      rw [lift_nil,List.append_nil] at hs
      generalize he : idx s = a at hr
      cases hr with
      | sky => exact (idx_ne _ he).elim
      | root | first => simp [idx,natT] at he
      | @mark r d' S hb hc =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact mark_ending ⟨hb,hc⟩ hs (by
          intro M hm P d s y h hs
          apply ih _ _ h hs
          simp [lift_nil];exact hm)
      | nil => exact .empty
      | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
        subst a
        let Q := R ++ liftBy (d+1+1) M
        have hh : Body g (idx r) (d+1+1) Q (app u v) := .mk hg ht hot
        have hn : standard ((P ++ block s d L) ++ block r (d+1) Q) := by
          simpa [block,Q] using hs
        have hu := ih Q (by change Q.length < ((L ++ (d+1,r+1,0)::Q) ++ liftBy (d+1) []).length; simp; omega) hh hn
        change Ending g s d (L ++ block r (d+1) Q) (feed (idx s) b r (app u v))
        generalize hy : app u v = y' at hu hf ⊢
        clear hh hn
        unfold Q at hu ⊢
        generalize R ++ liftBy (d+1+1) M = Z at hu hs ⊢
        cases hu with
        | tag ht => exact .wall (ht.wall hp hf)
        | wall hh => exact .wall (hh.up hp hf)
        | empty =>
          rw [hf.toLink.leaf]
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
end Ytosk.Inverse.Nested
