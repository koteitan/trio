import Inverse.SpireScope

/-! # The first column, and any finite number of copies, in a scope -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Normal (many omega_ot)
open BMRank (rank)
variable {d : Nat} {M L P : Mat} {x y b : T}

namespace Stage
variable (a : Stage d) {c : Scope d}

theorem empty (hc : a.mem c) : c.win [] z := by
  have h : c.win (liftBy d []) z := a.fill hc (M:=[]) (x:=z) (Tree.two (Interval.high_step 0))
  rw [lift_nil] at h
  exact fun {_ _} s hb hs ho => h s hb hs ho

theorem single (hc : a.mem c) : c.win [(d,1,0)] (Om one) := by
  intro P b s hb hs ho
  have hr : Deep.Reading d [(d,1,0)] (Om one) :=
    Deep.plain_cons (March.empty (d+1)) (March.empty d) (r:=0) (c:=z) (by decide) (by decide)
  have ht := c.read hr (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  let A := P ++ (c.f.fixed ++ c.left)
  have he : cap A d = P ++ c.part [(d,1,0)] := by simp [cap,A,Scope.part,List.append_assoc]
  have hn : Om one ≠ z := by decide
  have hu (u : T) := c.big hn (by decide) u
  rw [← he] at hs ⊢
  refine c.f.diagonal s (c.pos hn) (hu z).1 ht he (c.loc s.seed.atomic) hs ho ?_
  intro M x hm hst hot
  have hh : A ++ liftBy d M = P ++ c.part (liftBy d M) := by
    simp [A,Scope.part,List.append_assoc]
  rw [hh] at hst ⊢
  rw [(hu x).2] at hot ⊢
  exact a.fill hc hm s hb hst hot

theorem copies (h : Prefix d L x) (ha : ∀ c, a.mem c → c.win L x) (n : Nat)
    (hc : a.mem c) : c.win (many L n) (mulT x n) := by
  induction n generalizing c with
  | zero => exact fun {_ _} s hb hs ho => a.empty hc s hb hs ho
  | succ n ih =>
    obtain ⟨g,hg,hj⟩ := a.grow h ha c hc
    have he : many L (n+1) = L ++ many L n := by
      rw [many,many,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
      simp
    rw [he,mulT]
    exact fun {_ _} s hb hs ho => hj (ih hg) s hb hs ho

structure Stem where
  left : Mat
  value : T
  pre : Prefix (d+1) left value
  base : ∀ c, a.mem c → c.win ((d,1,0)::left) (Low.part value)

def bare : a.Stem where
  left := []
  value := z
  pre := Prefix.empty _
  base := fun _ hc => a.single hc

namespace Stem
variable {a} (v : a.Stem)
def branch (M : Mat) : Mat := (d,1,0)::(v.left ++ liftBy (d+1) M)
def item (x : T) := Low.part (app v.value x)
def Adds (M : Mat) (x : T) :=
  ∀ c, a.mem c → c.win (v.branch M) (v.item x)

theorem block (ht : Tree M x) : Prefix d (v.branch M) (v.item x) := by
  refine ⟨fun hi => node_floor (Canopy.floor_app v.pre.floor (Deep.ground ht (d+1)).shape.lower) 0 hi,?_⟩
  intro L y h ho
  have hx := isOT_app_left ho
  exact Deep.plain_cons (v.pre.read (Deep.ground ht (d+1)) (isOT_arg hx)) h (r:=0)
    (c:=app v.value x) (sf_ot hx) ho

end Stem
#print axioms single
#print axioms copies
end Stage
end Ytosk.Inverse.Spire
