import Inverse.FanEnd

namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Nested (upper_mono app_lt)
open Deep (nat_lt)


inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | ridgeCase {m k : Nat} : Ending g s d (face (d+1) s m k) (snow m k)
  | tag {m : Nat} {S : Cargo} : Bundle g m s S → allowed m S → Ending g s d (train (d+1) (s+1) m S ++ [(d+1,s+2,1)]) (app (cost m S) Lift.W)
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


theorem Branch.tag_ending (hs : Bundle g m s S) (h : Branch g k wT (d+2) A e y)
    (hk : k ≤ s) (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true) :
    Ending g s d (enclose s d m S (A++[(e,k+1,0)])) (app (cost m S) (upper y)) := by
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .branch (.tag hs h hk hl ho) (by omega)

theorem Ending.tag_up (hs : Bundle g m s S) (hp : Run g wT (d+2) L x b)
    (hh : Ending g r (d+2) M y) (hf : Edge wT x b r y)
    (hr : r ≤ s) (hl : feed wT b r y < bound m s) (ho : isOT (app (cost m S) (upper (feed wT b r y))) = true) :
    Ending g s d (enclose s d m S (L ++ block r (d+2) M)) (app (cost m S) (upper (feed wT b r y))) := by
  cases hh with
  | ridgeCase => exact .wall ((face_wall hp hf).tag hs hl ho)
  | tag ht hn => exact .wall ((ht.wall hn hp hf).tag hs hl ho)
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

theorem enclosed (hs : Bundle g m s S) (h : Body g wT (d+2) M y)
    (hl : y < bound m s) (ho : isOT (app (cost m S) (upper y)) = true)
    (hst : standard (P ++ block s d (enclose s d m S M)))
    (hn : allowed m S ∨ M ≠ [])
    (ih : Below g (enclose s d m S M).length) :
    Ending g s d (enclose s d m S M) (app (cost m S) (upper y)) := by
  obtain ⟨L,x,b,N,v,rfl,rfl,hr,ht,hv⟩ := h.unpack
  by_cases hm : N = []
  · subst N
    have he : v = z := by rw [← ht.eval];rfl
    rw [he,app_z_right] at ho hl ⊢
    rw [lift_nil,List.append_nil] at hst ih hn ⊢
    generalize heq : wT = a at hr
    cases hr with
    | nil | ridgeCase | peak | mark => exact (idx_ne _ heq.symm).elim
    | root => contradiction
    | sky => exact .tag hs (hn.resolve_right (by simp))
    | @snoc _ x b w u v r _ L R M hp hg ht hot hf =>
      subst a
      have hcap : r ≤ s := by
        rw [sky_eq hf] at hl
        exact bound_le (pieces_lt hl (isOT_arg hf.parent |> fun ho => by rwa [sky_eq hf] at ho)).2
      let Q := R ++ liftBy (d+2+1) M
      have hn : standard ((P ++ block s d (enclose s d m S L)) ++ block r (d+2) Q) := by
        simpa [block,Q,enclose] using hst
      have hu := ih (M := Q) (by simp [Q,enclose];omega) (.mk hg ht hot) hn
      exact hu.tag_up hs hp hf hcap hl ho
  by_cases hz : col N (N.length-1) = (0,0,0)
  · exact .repeating (box_repeat hs hr ht hm hz hv hl ho)
  rw [enclose,← List.cons_append,← List.append_assoc]
  exact .changing ((hr.change (by omega) ht (Tower.limit_cof ht hm hz).2 hv).tag hs hl ho) ht hm hz

theorem mark_ending (h : Bundle g m s S) (hn : allowed m S)
    (hst : standard (P ++ block s d (train (d+1) (s+1) m S)))
    (ih : Below g (train (d+1) (s+1) m S).length) :
    Ending g s d (train (d+1) (s+1) m S) (cost m S) := by
  induction S using List.reverseRecOn with
  | nil =>
    obtain rfl := hn.resolve_right (by simp)
    exact .empty
  | append_singleton S u _ =>
    obtain ⟨M,x⟩ := u
    have ht : Body g wT 0 M x := h.carry _ (List.mem_append_right _ List.mem_cons_self)
    have ho := h.ot
    rw [cost_more] at ho ⊢
    rw [train,Mountain.row_snoc,← List.append_assoc] at hst ih ⊢
    have hp : allowed m S ∨ liftBy (d+2) M ≠ [] := by
      by_cases ha : allowed m S
      · exact .inl ha
      obtain ⟨hm,hh⟩ := not_or.mp ha
      obtain rfl := not_not.mp hh
      refine .inr (List.length_pos_iff.mp ?_)
      rw [Groups.lift_length]
      exact List.length_pos_iff.mpr ((h.first.resolve_left hm) _ _ rfl)
    exact enclosed h.left (ht.lift _) (h.small _ (List.mem_append_right _ List.mem_cons_self)) ho hst hp ih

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
      | @ridgeCase r d' m k =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact .ridgeCase
      | @peak r d' m =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        rw [March.chain_end]
        have hh := Branch.active (g := g) (d := d) (.peak (s := s) (m := m) rfl)
        rw [List.append_assoc,List.singleton_append] at hh
        exact .active hh
      | @mark r d' m S hb hn hc =>
        obtain rfl : s = r := Nat.succ.inj (Strip.mono.injective he)
        exact mark_ending ⟨hb,hc⟩ hn hs (by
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
        | ridgeCase => exact .wall (face_wall hp hf)
        | tag ht hn => exact .wall (ht.wall hn hp hf)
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
end Ytosk.Inverse.Fan
