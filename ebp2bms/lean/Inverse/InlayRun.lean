import Inverse.InlayBranch

/-! # Extending a certified stem by 310 and iterating the construction -/
namespace Ytosk.Inverse.Inlay.Sub.Front
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Normal (many)
variable {P : Mat} {b : T} (v : Stem)

def stem (f : Front) (P : Mat) := (P ++ f.fixed) ++ (2,1,0)::v.left

theorem stem_located (f : Front) (ha : Atomic P) : Badge.Located (stem v f P) 3 := by
  have hw : Word 3 v.left v.value := by
    simpa [app_z_right] using v.word.join (Word.nil 3)
  intro N hi he
  exact Badge.Located.child (A:=P++f.fixed) (d:=2) (r:=0) (L:=v.left) (f.located ha)
    (Badge.layout hw).lower hi he

theorem item_big : cof (item v (Om one)) = .big z := by
  have hn : app v.value (Om one) ≠ z := fun h => (show Om one ≠ z by decide) (app_eq_z h).2
  have hc : cof (app v.value (Om one)) = .big z := by rw [cof_app _ (by decide : Om one ≠ z)];rfl
  rw [item,Low.part,cof,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc];rfl

theorem item_seq (x : T) : fs (item v (Om one)) x = item v x := by
  have hn : app v.value (Om one) ≠ z := fun h => (show Om one ≠ z by decide) (app_eq_z h).2
  have hc : cof (app v.value (Om one)) = .big z := by rw [cof_app _ (by decide : Om one ≠ z)];rfl
  rw [item,Low.part,fs,if_neg hn,if_neg (by rw [not_succ_of_cof_big hc];decide),hc]
  simp only [show lt z one = true from rfl,if_true]
  rw [fs_app _ (by decide : Om one ≠ z)];rfl

theorem extend (f : Front) :
    Supports (f.fixed ++ (2,1,0)::(v.left ++ [(3,1,0)])) (f.term (item v (Om one))) := by
  intro P b s hb hs ho
  have hr : Deep.Reading 3 [(3,1,0)] (Om one) :=
    Deep.plain_cons (March.empty 4) (March.empty 3) (r:=0) (c:=z) (by decide) (by decide)
  have hx : isOT (item v (Om one)) = true :=
    isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho)))
  have hl : Deep.Reading 2 ((2,1,0)::(v.left ++ [(3,1,0)])) (item v (Om one)) := by
    have hh := Deep.plain_cons (v.read hr (isOT_arg hx)) (March.empty 2) (r:=0)
      (c:=app v.value (Om one)) (sf_ot hx) (by rw [app_z_right];exact hx)
    rw [List.append_nil,app_z_right] at hh
    exact hh
  have he : cap (stem v f P) 3 = P ++ (f.fixed ++ (2,1,0)::(v.left ++ [(3,1,0)])) := by
    simp [stem,cap,List.append_assoc]
  rw [← he] at hs ⊢
  refine f.diagonal s (by simp [item,Low.part]) (item_big v) hl he (stem_located v f s.seed.atomic)
    hs ho ?_
  intro M x ht hst hot
  let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
  have hm : stem v f P ++ liftBy 3 M = P ++ (f.fixed ++ branch v M) := by
    simp [stem,branch,List.append_assoc]
  rw [hm] at hst ⊢
  rw [item_seq] at hot ⊢
  exact add_all v (D:=D) ht f s hb hst hot

def advance : Stem where
  left := v.left ++ [(3,1,0)]
  value := app v.value (Om one)
  word := .snoc (r:=0) v.word (Word.nil 4)
  read := by
    intro L y h ho
    rw [app_assoc] at ho ⊢
    rw [List.append_assoc]
    exact v.read (Deep.plain_cons (March.empty 4) h (r:=0) (c:=z) (by decide)
      (isOT_app_right ho)) ho
  base := extend v

def row (n : Nat) := advance^[n] bare

theorem row_succ (n : Nat) : row (n+1) = advance (row n) := Function.iterate_succ_apply' ..

theorem row_matrix (n : Nat) : (row n).left = many [(3,1,0)] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row_succ,advance]
    simp [ih,many,List.range_succ]

theorem row_arg (n : Nat) : (row n).value = mulT (Om one) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [row_succ,mulT_succ',← ih];rfl

#print axioms extend
#print axioms row_arg
end Ytosk.Inverse.Inlay.Sub.Front
