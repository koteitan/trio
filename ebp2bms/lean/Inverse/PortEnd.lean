import Inverse.PortWall

/-! # A moving or repeated forest behind the upgraded pair -/
namespace Ytosk.Inverse.Port
open T Levels Forest Ramp
open Stack (Tree Roots)
open Normal (Frame feed omega_ot omega_psi block)
open Mountain (upper reset tags shelf shelf_gt shelf_cut bare bare_row bare_weight
  weight row Cargo Link Mass Between weight_mem box repeated repeated_weight repeated_row)
open Groups (liftBy Sound)
variable {g a x y b t w : T} {r d n k s e : Nat} {A B L M N P R : Mat} {S U : Cargo}

open Mountain (stable_upper upper_limit upper_fs upper_succ box_step)
open Normal (many)

theorem nonempty (ht : Tree M (fs x (natT (n+1)))) (hc : cof x = .omega) : M ≠ [] := by
  intro he
  rw [he] at ht
  exact Normal.omega_pos hc n ht.eval.symm

theorem Valid.move (h : Valid U) (hc : cof x = .omega) (ho : isOT (app (value U) (upper x)) = true) :
    Changing g (idx r) d (train d (r+1) U ++ [(d,r+2,1)]) (d+1) x (app (value U) (upper x)) := by
  have hh := upper_limit (value U) hc
  refine ⟨by omega,hh.1,?_,?_⟩
  · intro n
    rw [hh.2]
    exact (Deep.upper_step hc ho _).2
  intro n N hg
  rw [hh.2,List.append_assoc]
  have hs := h.more hg (.inr (nonempty hg hc)) (Deep.upper_step hc ho _).1
  have ht := (Run.ship (g := g) (r := r) (d := d) hs (by simp)).body
  rw [train_more,value_more] at ht
  exact ht

theorem extra_empty (d r n : Nat) :
    train d (r+1) [] ++ many (box d (r+1) []) (n+1) = face d r n := by
  rw [← repeated_row _ _ _ z,show repeated [] z (n+1) = Mountain.bare (n+1) from rfl,bare_row,face_eq];rfl

theorem Valid.repeat (h : Valid U) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (ho : isOT (app (value U) (upper x)) = true) :
    Repeating g (idx r) d (train d (r+1) U ++ box d (r+1) M)
      (app (value U) (upper x)) := by
  have he := Groups.successor ht hm hz
  rw [he] at ho ⊢
  have hh := upper_succ (value U) (evaluate (expand M 1))
  refine ⟨hh,?_⟩
  intro n
  have hx := (omega_ot ho hh.cof (n+3)).1
  rw [upper_fs] at hx
  have hs (i : Nat) : Normal.Stable (app (value U) (upper (app (evaluate (expand M 1)) one)))
      (fs (app (value U) (upper (app (evaluate (expand M 1)) one))) (natT (i+1))) := by
    rw [upper_fs]
    apply stable_upper _ _ _ ho
    · simp [mulT,upper]
    intro q hq;exact ⟨_,summands_mulT ⟨_,_,rfl⟩ _ _ hq⟩
  let Q := train d (r+1) U ++ many (box d (r+1) (expand M 1)) (n+3)
  have he' (P : Mat) : expand (P ++ (train d (r+1) U ++ box d (r+1) M)) (n+3) = P ++ Q := by
    rw [← List.append_assoc,box_step _ _ _ ht hm hz,List.append_assoc]
  by_cases hn : U ≠ [] ∨ expand M 1 ≠ []
  · refine ⟨n+3,Q,.inr rfl,?_,hs _,he'⟩
    have hb := h.copies (ht.child hm 1).1 hn _ hx
    have hv := (Run.ship (g := g) (d := d) (r := r) hb (by simp [repeated])).body
    rw [value_append,repeated_weight,train_append,repeated_row] at hv
    rw [upper_fs];exact hv
  push Not at hn
  obtain ⟨rfl,hv⟩ := hn
  refine ⟨n+2,Q,.inl rfl,?_,hs _,he'⟩
  unfold Q
  rw [hv,extra_empty,upper_fs]
  have hu := (Run.ridgeCase (g := g) (d := d) (r := r) (k := n+2)).body
  rw [snow_eq,bare_weight] at hu
  exact hu

#print axioms Valid.repeat
end Ytosk.Inverse.Port

