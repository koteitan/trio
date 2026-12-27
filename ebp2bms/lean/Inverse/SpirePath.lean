import Inverse.SpirePair

/-! # A single index-one node with an unrestricted positive finite forest inside -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Levels
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
variable {d e k r : Nat} {M L A B N P : Mat} {x y u b : T} {F G H : T → T}

inductive Single (d : Nat) : Mat → T → Prop where
  | mk {M : Mat} {x : T} : Word (d+1) M x → Single d ((d,1,0)::M) (Low.part x)

theorem read_word (h : Word d M x) (ho : isOT x = true) : Deep.Reading d M x := by
  induction h with
  | ground ht => exact Deep.ground ht _
  | @cons r d L R a b _ _ ih ig =>
    have hv : isOT (app (node r a) b) = true := ho
    exact Deep.plain_cons (ih (isOT_arg (isOT_app_left hv))) (ig (isOT_app_right hv))
      (r:=r) (c:=a) (sf_ot (isOT_app_left hv)) hv

theorem Single.pre (h : Single d M x) : Prefix d M x := by
  cases h with
  | @mk L u hw =>
    refine ⟨fun hi => node_floor (Badge.layout hw).lower 0 hi,?_⟩
    intro N y hn ho
    have hx := isOT_app_left ho
    exact Deep.plain_cons (read_word hw (isOT_arg hx)) hn (r:=0) (c:=u) (sf_ot hx) ho

inductive Path (d : Nat) : Mat → Nat → (T → T) → Prop where
  | start {L : Mat} {u : T} : Full (d+1) L u →
      Path d ((d,1,0)::L) (d+1) (fun x => Low.part (app u x))
  | step {e r : Nat} {A L : Mat} {F : T → T} {u : T} : Path d A e F → Full (e+1) L u →
      Path d (A ++ (e,r+1,0)::L) (e+1) (fun x => F (node r (app u x)))

namespace Path
variable (h : Path d A e F)
include h

theorem fill (hw : Word e M x) : Single d (A ++ M) (F x) := by
  induction h generalizing M x with
  | start hf => rw [List.cons_append]; exact .mk (hf.join hw)
  | step _ hf ih =>
    rw [List.append_assoc,List.cons_append];exact ih ((hf.join hw).single _)

theorem mono : StrictMono F := by
  induction h with
  | start _ =>
    intro x y he
    exact psi_lt_psi.mpr (.inr (.inl ⟨rfl,(app_lt_app_left_iff _).mpr he⟩))
  | step _ _ ih =>
    intro x y he
    exact ih (psi_lt_psi.mpr (.inr (.inl ⟨rfl,(app_lt_app_left_iff _).mpr he⟩)))

theorem pos : 0 < e := by cases h <;> omega

theorem ne (x : T) : F x ≠ z := by
  induction h generalizing x with
  | start => simp [Low.part]
  | step _ _ ih => exact ih _

theorem located (hl : Badge.Located B d) : Badge.Located (B ++ A) e := by
  induction h with
  | start hw =>
    intro N hi he
    exact Badge.Located.child (r:=0) hl (Badge.layout hw.word).lower hi he
  | @step e r A L F u _ hw ih =>
    rw [← List.append_assoc]
    intro N hi he
    exact Badge.Located.child (r:=r) ih (Badge.layout hw.word).lower hi he

theorem seq (hn : x ≠ z) (hc : cof x = .omega) (n : Nat) :
    cof (F x) = .omega ∧ fs (F x) (natT n) = F (fs x (natT n)) := by
  have aux (a : T) (r : Nat) {y : T} (hy : y ≠ z) (he : cof y = .omega) :
      cof (node r (app a y)) = .omega ∧
      fs (node r (app a y)) (natT n) = node r (app a (fs y (natT n))) := by
    have hh := Normal.omega_psi (idx r) (show cof (app a y) = .omega by rw [cof_app _ hy,he]) n
    rw [fs_app _ hy] at hh
    exact hh
  induction h generalizing x with
  | start => exact aux _ 0 hn hc
  | @step e r A L F u _ _ ih =>
    have hh := aux u r hn hc
    have hv := ih (by simp [node]) hh.1
    rw [hh.2] at hv
    exact hv

theorem big (hn : x ≠ z) (hc : cof x = .big z) (t : T) :
    cof (F x) = .big z ∧ fs (F x) t = F (fs x t) := by
  have aux (a : T) (r : Nat) {y : T} (hy : y ≠ z) (he : cof y = .big z) :
      cof (node r (app a y)) = .big z ∧
      fs (node r (app a y)) t = node r (app a (fs y t)) := by
    have ha : app a y ≠ z := fun h => hy (app_eq_z h).2
    have hh : cof (app a y) = .big z := by rw [cof_app _ hy,he]
    have hs := not_succ_of_cof_big hh
    constructor
    · rw [node,cof,if_neg ha,if_neg (by rw [hs];decide),hh];simp [Hole.idx_pos]
    rw [node,fs,if_neg ha,if_neg (by rw [hs];decide),hh]
    simp only [show lt z (idx r) = true from rfl,if_true,fs_app _ hy];rfl
  induction h generalizing x with
  | start => exact aux _ 0 hn hc
  | @step e r A L F u _ _ ih =>
    have hh := aux u r hn hc
    have hv := ih (by simp [node]) hh.1
    rw [hh.2] at hv
    exact hv

end Path

/-- Follow the final summand until a positive leaf or a lifted matrix. -/
def Last (d : Nat) (N : Mat) (y : T) :=
  ∃ A e F, Path d A e F ∧
    ((∃ r, N = A ++ [(e,r+1,0)] ∧ y = F (Om (idx r))) ∨
      ∃ M x, Tree M x ∧ M ≠ [] ∧ N = A ++ liftBy e M ∧ y = F x)

theorem last_in (h : Path d A e F) (hw : Word (e+1) M x) (r : Nat) :
    Last d (A ++ (e,r+1,0)::M) (F (node r x)) := by
  induction M using (measure List.length).wf.induction generalizing A e F x r with
  | h M ih =>
    rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
    · exact ⟨_,_,_,h.step (r:=r) hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
    cases hf with
    | nil => exact ⟨_,_,_,h,.inl ⟨r,rfl,rfl⟩⟩
    | @snoc s _ L R u v hl hr =>
      simpa using ih (r:=s) R (by change R.length < (L ++ (e+1,s+1,0)::R).length; simp; omega)
        (h.step (r:=r) hl) hr

theorem Single.last (h : Single d N y) : N = [(d,1,0)] ∧ y = Om one ∨ Last d N y := by
  cases h with
  | mk hw =>
    rcases hw.split with ⟨L,R,u,v,rfl,rfl,hl,hr,hn⟩|hf
    · exact .inr ⟨_,_,_,.start hl,.inr ⟨_,_,hr,hn,by simp,rfl⟩⟩
    cases hf with
    | nil => exact .inl ⟨rfl,rfl⟩
    | @snoc s _ L R u v hl hr =>
      right;simpa using last_in (d:=d) (.start hl) hr s

#print axioms Single.last
end Ytosk.Inverse.Spire
