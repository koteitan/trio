import Inverse.SpireDepth

/-! # Arbitrary finite forests of index-one nodes with certified countable leaves -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
variable {d : Nat} {M L P : Mat} {x y b : T}

/-- A forest with a proof uniform in the enclosing context at a fixed depth. -/
structure Universal (d : Nat) (L : Mat) (x : T) : Prop extends Prefix d L x where
  win : ∀ (a : Stage d) (c : Scope d), a.mem c → c.win L x

namespace Universal

theorem empty (d : Nat) : Universal d [] z :=
  ⟨Prefix.empty _,fun a _ hc => a.empty hc⟩

theorem join (h : Universal d L x) (g : Universal d M y) :
    Universal d (L ++ M) (app x y) := by
  refine ⟨h.toPrefix.join g.toPrefix,?_⟩
  intro a c hc
  obtain ⟨e,he,hj⟩ := a.grow h.toPrefix (h.win a) c hc
  exact fun {_ _} s hb hs ho => hj (g.win a e he) s hb hs ho

def stem (h : Universal (d+1) L x) (a : Stage d) : a.Stem where
  left := L
  value := x
  pre := h.toPrefix
  base := by
    intro c hc
    have hh : a.deeper.mem (c.child a.bare.pre) := ⟨c,a.bare,hc,rfl⟩
    intro P b s hb hs ho
    exact (c.child_win a.bare.pre).mp (h.win _ _ hh) s hb hs ho

theorem branch (h : Universal (d+1) L x) (ht : Tree M y) :
    Universal d ((d,1,0)::(L ++ liftBy (d+1) M)) (Low.part (app x y)) := by
  constructor
  · refine ⟨fun hi => node_floor (Canopy.floor_app h.floor (Deep.ground ht (d+1)).shape.lower) 0 hi,?_⟩
    intro N u hn ho
    have hx := isOT_app_left ho
    exact Deep.plain_cons (h.read (Deep.ground ht (d+1)) (isOT_arg hx)) hn (r:=0)
      (c:=app x y) (sf_ot hx) ho
  intro a c hc
  let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
  exact fun {_ _} s hb hs ho => (h.stem a).add_all (D:=D) ht c hc s hb hs ho

theorem node (h : Universal (d+1) L x) :
    Universal d ((d,1,0)::L) (Low.part x) := by
  have ht : Tree [] z := Tree.two (Interval.high_step 0)
  simpa [lift_nil,app_z_right] using h.branch ht
end Universal

def chain (d n : Nat) := copies [(d,1,0)] 1 n
def height (n : Nat) := Low.part^[n] z

theorem chain_succ (d n : Nat) : chain d (n+1) = (d,1,0)::chain (d+1) n := by
  rw [chain,chain,copies,copies,Nat.add_comm n 1,List.range_add,
    List.flatMap_append,List.flatMap_map]
  simp [lift_shift,TRIO.shiftr01,Nat.add_left_comm,Nat.add_comm]

theorem all_heights (d n : Nat) : Universal d (chain d n) (height n) := by
  induction n generalizing d with
  | zero => exact Universal.empty _
  | succ n ih =>
    rw [chain_succ,show height (n+1) = Low.part (height n) from Function.iterate_succ_apply' ..]
    exact (ih _).node

def pair (d : Nat) : Mat := [(d,1,0),(d+1,2,0)]
def apex := Low.part (Om two)

theorem span (d : Nat) : Span 0 d [(d,1,0)] (d+1) Low.part :=
  .start (L:=[]) (a:=z) .nil

theorem apex_seq (n : Nat) : cof apex = .omega ∧ fs apex (natT n) = height (n+1) :=
  (span 2).diagonal n

theorem pair_seq (A : Mat) (d n : Nat) :
    expand (A ++ pair d) n = A ++ chain d n := by
  let N := A ++ pair d
  have h1 : col N A.length = (d,1,0) := Blocks.col_right A (pair d) 0
  have h2 : col N (A.length+1) = (d+1,2,0) := Blocks.col_right A (pair d) 1
  have he : par N 0 (A.length+1) = some A.length := by
    rw [par0_spec,e0_of_col h1,e0_of_col h2]
    exact ⟨by omega,by omega,fun j hj hj' => by omega⟩
  have hp : par N 1 (A.length+1) = some A.length := by
    rw [par,he,climb,if_pos (by rw [e1_of_col h1,e1_of_col h2];decide)]
  apply Eq.trans _ (show A ++ copies [(d,1,0)] (d+1-d) n = A ++ chain d n by
    rw [show d+1-d=1 by omega];rfl)
  have hh := expand_span (span d) A
  rw [List.append_assoc, List.length_append] at hh
  exact hh hp n

theorem pair_prefix (d : Nat) : Prefix d (pair d) apex := by
  have hr : Deep.Reading (d+1) [(d+1,2,0)] (Om two) :=
    Deep.plain_cons (March.empty (d+2)) (March.empty (d+1)) (r:=1) (c:=z) (by decide) (by decide)
  refine ⟨fun hi => node_floor hr.shape.lower 0 hi,?_⟩
  intro M x h ho
  exact Deep.plain_cons hr h (r:=0) (c:=Om two) (sf_ot (isOT_app_left ho)) ho

#print axioms Universal.branch
#print axioms all_heights
#print axioms pair_seq
end Ytosk.Inverse.Spire
