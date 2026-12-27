import Inverse.PortEnd

/-! # Classifying the last column through nested markers -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Deep (enclose through upper_step nat_lt cap_le pieces_lt Small Reading ground trail cap idx_lt idx_ne Packet Raw Fleet shift shift_back shift_zero shift_row shift_next shift_ground)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Nested (upper_mono app_lt)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Badge (Layout Floor)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | port {S : Cargo} : Port.Valid S → S ≠ [] → Ending g s d
      (Port.train (d+1) (s+1) S ++ [(d+1,s+2,1)]) (app (Port.value S) Lift.W)
  | ridgeCase {k : Nat} : Ending g s d (face (d+1) s k) (snow k)
  | tag {S : Cargo} : Bundle g s S → Ending g s d (row (d+1) (s+1) S ++ [(d+1,s+2,1)]) (app (weight S) Lift.W)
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


theorem Branch.tag_ending (hs : Bundle g s S) (h : Branch g k wT (d+2) A e y)
    (hk : k ≤ s) (hl : y < cap s) (ho : isOT (app (weight S) (upper y)) = true) :
    Ending g s d (enclose s d S (A++[(e,k+1,0)])) (app (weight S) (upper y)) := by
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .branch (.tag hs h hk hl ho) (by omega)

theorem Ending.tag_up (hs : Bundle g s S) (hp : Run g wT (d+2) L x b)
    (hh : Ending g r (d+2) M y) (hf : Edge wT x b r y)
    (hr : r ≤ s) (hl : feed wT b r y < cap s) (ho : isOT (app (weight S) (upper (feed wT b r y))) = true) :
    Ending g s d (enclose s d S (L ++ block r (d+2) M)) (app (weight S) (upper (feed wT b r y))) := by
  cases hh with
  | port h hn => exact .wall ((h.wall hn hp hf).tag hs hl ho)
  | ridgeCase => exact .wall ((face_wall hp hf).tag hs hl ho)
  | tag ht => exact .wall ((ht.wall hp hf).tag hs hl ho)
  | wall hh => exact .wall ((hh.up hp hf).tag hs hl ho)
  | empty =>
    rw [hf.leaf] at hl ho ⊢
    exact (Branch.leaf hp hf).tag_ending hs (by omega) hl ho
  | @branch k e A y hb hk =>
    have h' := Branch.up hp hb (Strip.mono hk) hf
    rw [block,← List.cons_append,← List.append_assoc]
    exact h'.tag_ending hs (by omega) hl ho
  | active ha => exact .active (ha.tag hs hp hf hl ho)
  | changing hc ht hm hz =>
    rw [block,← List.cons_append,← List.append_assoc,enclose,← List.cons_append,← List.append_assoc]
    exact .changing ((hc.up hp hf).tag hs hl ho) ht hm hz
  | tip htip => exact .repeating ((htip.up hp hf).tag hs hl ho)
  | repeating he => exact .repeating ((he.up hp hf).tag hs hl ho)

def Below (g : T) (n : Nat) : Prop :=
  ∀ {M : Mat}, M.length < n → ∀ {P d s y}, Body g (idx s) (d+1) M y →
    standard (P ++ block s d M) → Ending g s d M y

theorem enclosed (hs : Bundle g s S) (h : Body g wT (d+2) M y)
    (hl : y < cap s) (ho : isOT (app (weight S) (upper y)) = true)
    (hst : standard (P ++ block s d (enclose s d S M)))
    (ih : Below g (enclose s d S M).length) :
    Ending g s d (enclose s d S M) (app (weight S) (upper y)) := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  by_cases hm : N = []
  · subst N
    have he : v = z := by rw [← ht.eval];rfl
    rw [he,app_z_right] at ho hl ⊢
    rw [lift_nil,List.append_nil] at hst ih ⊢
    generalize heq : wT = a at hr
    cases hr with
    | nil | ship | ridgeCase | peak | mark => exact (idx_ne _ heq.symm).elim
    | root => contradiction
    | sky => exact .tag hs
    | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
      subst a
      have hcap : r ≤ s := by
        rw [sky_eq hf] at hl
        exact cap_le (pieces_lt hl (isOT_arg hf.parent |> fun ho => by rwa [sky_eq hf] at ho)).2
      let Q := R ++ liftBy (d+2+1) M
      have hn : standard ((P ++ block s d (enclose s d S L)) ++ block r (d+2) Q) := by
        simpa [block,Q,enclose] using hst
      have hu := ih (M := Q) (by simp [Q,enclose];omega) (.mk hg ht hot) hn
      exact hu.tag_up hs hp hf hcap hl ho
  by_cases hz : col N (N.length-1) = (0,0,0)
  · exact .repeating (box_repeat hs hr ht hm hz hv hl ho)
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .changing ((hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 hv).tag hs hl ho) ht hm hz

theorem mark_ending (h : Bundle g s S)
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
    exact enclosed h.left (ht.lift _) (h.small _ (List.mem_append_right _ List.mem_cons_self)) ho hst ih

theorem ship_ending (h : Port.Valid S) (hn : S ≠ []) :
    Ending g s d (Port.train (d+1) (s+1) S) (Port.value S) := by
  induction S using List.reverseRecOn with
  | nil => contradiction
  | append_singleton U m _ =>
    obtain ⟨M,x⟩ := m
    have ht : Tree M x := h.sound _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ordered
    rw [Port.value_more] at ho ⊢
    rw [Port.train_more]
    by_cases hm : M = []
    · subst M
      have hx : x = z := by rw [← ht.eval];rfl
      subst x
      rw [box,lift_nil]
      exact .port h.left (by intro hu;subst U;exact h.first _ _ rfl rfl)
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact .repeating (h.left.repeat ht hm hz ho)
    rw [box,← List.singleton_append,← List.append_assoc]
    exact .changing (h.left.move (Tower.limit_cof ht hm hz).2 ho) ht hm hz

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
      | root => simp [idx,natT] at he
      | @ship r d' S hv hn =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact ship_ending hv hn
      | @ridgeCase r d' k =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .ridgeCase
      | @peak r d' =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .active (Branch.active (A := [(d+1,s+2,1)]) (.peak rfl))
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
        | port h hn => exact .wall (h.wall hn hp hf)
        | ridgeCase => exact .wall (face_wall hp hf)
        | tag ht => exact .wall (ht.wall hp hf)
        | wall hh => exact .wall (hh.up hp hf)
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
end Ytosk.Inverse.Ramp
