import Inverse.GroveRiseLimit

/-! # Reading the peak followed by a row of markers -/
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

def form (S : Cargo) (r d : Nat) := top r d ++ row d r S
def arg (S : Cargo) := app threshold (weight S)

theorem read (h : Reading (d+1) L a) (hsound : Sound S) (ho : isOT (weight S) = true) (r : Nat) :
    Front d r (form S r (d+1) ++ L) (summands (app (arg S) a)) := by
  rw [form,List.append_assoc,arg,app_assoc]
  refine ⟨?_,by simp [top],rfl,?_⟩
  · rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    exact Mountain.row_floor h.shape r S
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  intro D N i p ρ hw hp he hg hs hc hf
  let J := row (d+1) r S ++ L
  have hJ : Port.Start (d+1) r J := Port.row_start h.shape _ _
  change Slice N D (d+1) i ((d+1,r+1,1)::(pair d r ++ J)) at hw
  change ρ.v i = wT ∧ (list N p i (i+((d+1,r+1,1)::(pair d r ++ J)).length)).map _ = _ ∧
    ∀ j k, i ≤ j → j < i+((d+1,r+1,1)::(pair d r ++ J)).length → upg N j = some k →
      i ≤ k ∧ k < i+((d+1,r+1,1)::(pair d r ++ J)).length
  obtain ⟨hj,hm,hw'⟩ := Port.split_marker hw hJ
  obtain ⟨hwv,hx,hy,hz⟩ := Peak.value hm he hj hp hc hf hg
  have hp' : Place N D p (d+1) (i+1+(pair d r).length) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (Peak.lower d r) hj' hj'')
  have hprev : Clear N p (i+1+(pair d r).length) := by
    intro k hk
    change i+3 = k+1 at hk
    rw [← Nat.succ.inj hk]
    exact .inr hz
  obtain ⟨_,hu,hv⟩ := Port.row_read h hsound ho hw' hp' he hg (.inl hprev) hs hc hf
  rw [Port.marker_list hw (Peak.lower _ _) hJ hs hp,List.map_cons,hu,hx]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';cases hu';exact ⟨le_rfl,by simp [pair]⟩
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hz] at hu';contradiction
  simp only [List.length_cons,List.length_append,pair,List.length_nil,J] at hh hv ⊢
  have := hv _ _ (by omega) (by omega) hu';omega

theorem initial (hs : Sound S) (ho : isOT (psi z (arg S) z) = true) (r : Nat) :
    Top r (form S (r+1)) (arg S) := by
  have hx := isOT_app_right (isOT_arg ho)
  refine ⟨?_,?_,?_,Fan.to_node ho r,?_⟩
  · intro d
    have hh : Layout d [] := ⟨by simp,by simp⟩
    have hf : Floor d (row d (r+1) S) := by
      intro i;simpa using (Mountain.row_floor hh (r+1) S (i:=i))
    rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    exact hf (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  · intro d e
    rw [form,Deep.shift,List.map_append,← Deep.shift,← Deep.shift,Deep.shift_row,
      (Peak.basic r).shift];rfl
  · intro d n
    rw [form,lift_shift,TRIO.shiftr01,List.map_append]
    have ht := (Peak.basic r).lift d n
    have hr := Mountain.row_lift d (r+1) n S
    rw [lift_shift,TRIO.shiftr01] at ht hr
    rw [ht,hr];rfl
  intro d M y h ht
  exact ⟨_,read h hs hx _,Mountain.total ht⟩

#print axioms initial
end AfterPeak
end Ytosk.Inverse.Grove

