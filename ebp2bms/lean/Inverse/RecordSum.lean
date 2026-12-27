import Inverse.AfterGaps
/-! # Concatenating forests after normalization at each node -/
namespace Ytosk.Inverse.Levels
open T Forest Graft Groups
open Stack (Tree)
open Woods (list)
variable {P N M L R : Mat} {d r i p n s : Nat} {x y a b c : T} {ρ : Valn}

theorem Records.cons (hl' : Records (d+1) L a) (hr' : Records d R b)
    (he' : sf (Levels.node r a) = Levels.node r c)
    (ho : isOT (app (Levels.node r c) b) = true) :
    Records d ((d,r+1,0)::(L++R)) (app (Levels.node r c) b) := by
  obtain ⟨_,hl⟩ := hl'.shape
  obtain ⟨_,hr⟩ := hr'.shape
  refine ⟨⟨_,Word.cons (r := r) hl hr⟩,ho,?_⟩
  intro N i p ρ h ha hs hc hf
  have ht := h.size
  simp only [List.length_cons,List.length_append] at ht
  obtain ⟨he,h₁,h₂⟩ := h.cons hr
  have hi : i < N.length := by omega
  have hp := ha.child hs hi he
  have hu := ha.plain hs hi he (h₁.next_clean hl)
  have hpv := finite_child ha hc hs hf hi he hu
  obtain ⟨ul,vl⟩ := hl'.read h₁ hp hs hc hpv
  obtain ⟨ur,vr⟩ := hr'.read h₂ (h.tail_seat hl hr ha) hs hc hf
  constructor
  · have hv : ρ.v i = idx r := by rw [hpv i (.refl i),e1_of_col he]; rfl
    have hh : sumN (summands a) = a := by
      simpa [sumN_nil] using Graft.fold (l := []) (t := a) (by simpa [sumN_nil] using hl'.ot)
    unfold Levels.node at he'
    rw [list_cons h hl hr hs ha,List.map_cons,ur,Lift.clean (e2_of_col he),(hc _ hi).1,
      oRhs,hv,h₁.children_all hp rfl,ul,hh,he']; rfl
  intro j k hj hj' hu'
  simp only [List.length_cons,List.length_append] at hj'
  rcases hj.eq_or_lt with rfl|hj
  · rw [hu] at hu'; contradiction
  rcases lt_or_ge j (i+1+L.length) with hh|hh
  · exact Nat.le_of_lt (vl _ _ hj hh hu')
  have := vr _ _ hh (by omega) hu'
  omega

/-- A list of positive-index terms, read uniformly before any admissible suffix. -/
def Before (d : Nat) (M : Mat) (x : T) : Prop :=
  ∀ {R : Mat} {y : T}, Records d R y → isOT (app x y) = true → Records d (M++R) (app x y)

theorem Before.nil : Before d [] z := fun h _ => h

theorem Before.snoc (h : Before d L x) (hv : Records (d+1) M a)
    (he : sf (node r a) = node r c) :
    Before d (L ++ (d,r+1,0)::M) (app x (node r c)) := by
  intro R y hr ho
  rw [app_assoc] at ho
  rw [List.append_assoc,List.cons_append,app_assoc]
  exact h (hv.cons hr he (isOT_app_right ho)) ho

theorem Before.end_nil (h : Before d L x) (ho : isOT x = true) : Records d L x := by
  simpa using h (record (Word.nil d) rfl) (by simpa)

theorem Before.ground (h : Before d L x) (ht : Tree M y) (ho : isOT (app x y) = true) :
    Records d (L ++ liftBy d M) (app x y) :=
  h (record (.ground ht) ht.data.2.2.ot) ho

theorem normalize (r : Nat) (hx : isOT x = true) :
    sf (node r x) = node r (spArg (idx r) z x) := by
  rw [node,sf,sf_ot (show isOT (idx r) = true from isOT_natT _),sf_ot hx,sf,add_z_right,sp_eq_spArg]
  rfl

#print axioms Before.snoc
end Ytosk.Inverse.Levels
