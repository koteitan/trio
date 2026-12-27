import Inverse.GroveMarkers
import Ytosk.WF

/-! # A row of certified countable arguments at every positive finite index -/
namespace Ytosk.Inverse.Grove
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
namespace AfterPeak
open Peak (top pair)
open Mountain (bare bare_row bare_weight bare_bundle)
variable {S : Cargo}
open Normal (block omega_psi omega_ot many)
open Principal (standard)
open Mountain (repeated repeated_weight repeated_row box_step upper_limit upper_succ upper_fs)
variable {U V : Cargo}

theorem mass (ho : isOT (arg S) = true) : Mountain.Mass (arg S) := by
  refine ⟨ho,(show Lift.W ≤ threshold by decide).trans (le_app_self _ _),?_⟩
  intro q hq
  rw [arg,summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · rw [List.mem_singleton.mp hq];decide
  exact Mountain.weight_mem hq

theorem snoc (S : Cargo) (M : Mat) (x : T) (r d : Nat) :
    form (S++[(M,x)]) r d = form S r d ++ box d r M := by
  simp [form,Mountain.row_snoc]

theorem add (S : Cargo) (M : Mat) (x : T) :
    arg (S++[(M,x)]) = app (arg S) (upper x) := by
  rw [arg,Mountain.weight_snoc,← app_assoc];rfl

theorem repeated_arg (S : Cargo) (M : Mat) (x : T) (n : Nat) :
    arg (S++repeated M x n) = app (arg S) (mulT (upper x) n) := by
  rw [arg,Mountain.weight_app,repeated_weight,← app_assoc];rfl

theorem row_repeat (S : Cargo) (M : Mat) (x : T) (n r d : Nat) :
    form (S++repeated M x n) r d = form S r d ++ many (box d r M) n := by
  rw [form,Mountain.row_app,repeated_row,← List.append_assoc];rfl

theorem sound (hs : Sound S) (hu : Sound U) : Sound (S++U) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hs p) (hu p)

theorem step (hs : Sound S) (ht : Tree M x) : Sound (S++[(M,x)]) :=
  sound hs (by intro p hp;rw [List.mem_singleton.mp hp];exact ht)

theorem repeat_between (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (S : Cargo) (P : Mat) (d r n : Nat) :
    Mountain.Between (P ++ block r d (form (S++[(M,x)]) (r+1) (d+1)))
      (P ++ block r d (form (S++repeated (expand M 1) (evaluate (expand M 1)) (n+2)) (r+1) (d+1))) n := by
  let A := P ++ block r d (form S (r+1) (d+1))
  have he (L : Mat) : P ++ block r d (form S (r+1) (d+1) ++ L) = A ++ L := by
    rw [show A = _ from rfl,List.append_assoc];rfl
  rw [snoc,row_repeat,he,he]
  refine ⟨box (d+1) (r+1) (expand M 1),[],?_,?_⟩
  · rw [box_step _ _ _ ht hm hz,List.append_assoc]
    simp [A,many,List.range_succ]
  rw [box_step _ _ _ ht hm hz,List.append_nil]

def EarlierRow (g b : T) := ∀ S, Sound S → isOT (psi z (arg S) z) = true →
  arg S < b → Rise.Family g (arg S) (form S)

theorem approx (ih : EarlierRow g b) (hc : cof b = .omega)
    (ho : isOT (psi z b z) = true) (hs : Sound S) (he : arg S = fs b (natT n)) :
    Rise.Family g (arg S) (form S) := by
  apply ih _ hs
  · rw [he,← (omega_psi z hc _).2]
    exact (omega_ot ho (omega_psi _ hc 0).1 _).1
  rw [he];exact (omega_ot (isOT_arg ho) hc n).2

theorem succ_family (hs : Sound S) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0))
    (ho : isOT (psi z (arg (S++[(M,x)])) z) = true)
    (ih : EarlierRow g (arg (S++[(M,x)]))) :
    Rise.Family g (arg (S++[(M,x)])) (form (S++[(M,x)])) := by
  have hu := (ht.child hm 1).1
  have hx := Groups.successor ht hm hz
  let Q (n : Nat) := S++repeated (expand M 1) (evaluate (expand M 1)) (n+2)
  have hc : cof (arg (S++[(M,x)])) = .omega := by
    rw [add,hx];exact (upper_succ _ _).cof
  have he (n : Nat) : arg (Q n) = fs (arg (S++[(M,x)])) (natT (n+2)) := by
    unfold Q;rw [repeated_arg,add,hx,upper_fs]
  refine ⟨mass (isOT_arg ho),ho,?_⟩
  intro r d
  refine Run.extra (J:=fun n => n+2) (Q:=fun i n => form (Q n) (r+1) (i+1))
    ⟨initial (step hs ht) ho _,hc,?_⟩ ?_
  · intro n
    refine ⟨by omega,.inl ?_,fun i => ⟨n,le_rfl,fun P => repeat_between ht hm hz S P i r n⟩⟩
    rw [← he]
    have hh := isOT_arg ho
    rw [add] at hh
    unfold Q;rw [repeated_arg,add]
    exact Mountain.stable_upper _ (by simp [mulT,upper,app]) (fun q hq =>
      ⟨_,summands_mulT ⟨_,_,rfl⟩ _ q hq⟩) hh
  intro i n
  rw [← he]
  exact ((approx ih hc ho (sound hs (Mountain.repeated_sound hu _)) (he n)).read _ _).body

theorem limit_family (hs : Sound S) (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) ≠ (0,0,0))
    (ho : isOT (psi z (arg (S++[(M,x)])) z) = true)
    (ih : EarlierRow g (arg (S++[(M,x)]))) :
    Rise.Family g (arg (S++[(M,x)])) (form (S++[(M,x)])) := by
  have hx := (Tower.limit_cof ht hm hz).2
  have hc : cof (arg (S++[(M,x)])) = .omega := by rw [add];exact (upper_limit _ hx).1
  refine ⟨mass (isOT_arg ho),ho,?_⟩
  intro r d
  let E (i : Nat) := form S (r+1) (i+1) ++ [(i+1,r+2,1)]
  refine Run.mobile (E:=E) ⟨initial (step hs ht) ho _,?_,ht,hm,hz,hc,?_⟩ ?_
  · intro i;rw [snoc];simp [E,box]
  · intro n
    have hh := isOT_arg ho
    rw [add] at hh ⊢
    rw [(upper_limit _ hx).2]
    exact (Deep.upper_step hx hh _).2
  intro i n N hg
  have he : arg (S++[(N,fs x (natT (n+2)))]) = fs (arg (S++[(M,x)])) (natT (n+2)) := by
    rw [add,add,(upper_limit _ hx).2]
  have hr := ((approx ih hc ho (step hs hg) he).read r (i+1)).body
  rw [snoc,he] at hr
  simpa [box,E] using hr

theorem all_families (g : T) (hs : Sound S) (ho : isOT (psi z (arg S) z) = true) :
    Rise.Family g (arg S) (form S) := by
  generalize he : arg S = t at ho ⊢
  induction t using WellFounded.induction wf_OT generalizing S with
  | h t rec =>
    subst t
    have ih : EarlierRow g (arg S) :=
      fun U hu hv hl => rec _ ⟨isOT_arg hv,isOT_arg ho,hl⟩ hu rfl hv
    induction S using List.reverseRecOn with
    | nil => exact family g 0
    | append_singleton S q _ =>
      obtain ⟨M,x⟩ := q
      have ht : Tree M x := hs _ (List.mem_append_right _ List.mem_cons_self)
      have hs' : Sound S := fun p hp => hs _ (List.mem_append_left _ hp)
      by_cases hm : M = []
      · subst M
        have hx : x = z := by rw [← ht.eval];rfl
        subst x
        have hh := initial hs ho
        rw [arg_next] at ho ih ⊢
        rw [arg_next,append_form] at hh
        rw [append_form]
        exact (ih _ hs' (ot_prefix ho) (lt_app_of (by decide))).extend (copies hs') ho hh
      by_cases hz : col M (M.length-1) = (0,0,0)
      · exact succ_family hs' ht hm hz ho ih
      exact limit_family hs' ht hm hz ho ih

#print axioms all_families
end AfterPeak
end Ytosk.Inverse.Grove

