import Inverse.VaultFront

/-! # Repeating 220 an arbitrary number of times -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
namespace Row
variable (h : Row S u)

theorem panel_pre (hp : Prefix (d+1) M x) :
    Prefix d (panel d M) (node 0 (amount x)) := by
  refine ⟨fun hi => Spire.node_floor (Canopy.floor_app
    (Canopy.piece_floor _ _ Canopy.roof_tree) hp.floor) 0 hi,?_⟩
  intro N y hn ho
  have hx : isOT (node 0 (amount x)) = true := isOT_app_left ho
  have hw := hp.read (March.empty (d+1)) (by
    rw [app_z_right];exact isOT_app_right (isOT_arg hx))
  rw [app_z_right,List.append_nil] at hw
  have ht := read_shell Canopy.roof_tree (by decide) hw hx
  exact ht.cons hn (r:=0) (sf_ot hx) ho

include h in
theorem inner_next (a' : Tier d) (hl : amount (app u (Om two)) ≤ a'.bound) :
    Good a' (panel d (addLeaf S d)) (node 0 (amount (app u (Om two)))) := by
  have hp := panel_pre ((h.pre d).join (leaf (d+1)))
  have he : amount (app u (Om two)) = peak u := (app_assoc _ _ _).symm
  rw [he] at hp hl ⊢
  have hl' : amount u ≤ a'.bound := (le_app_self _ _).trans hl
  intro c hc P b s hb hs ho
  let D : trio.State := ⟨_,hs⟩
  have hr : Roots D.1 (c.val b (node 0 (peak u))) := (c.data s hp hs ho).2.2
  have hd : D.1 = c.leftM P ++ panel d (S d) ++ [(d+1,2,0)] := by
    rw [List.append_assoc,panel,List.append_assoc]
    exact Spire.ctx _ _ _
  have hv := c.lim b (x:=node 0 (peak u)) (by simp [node]) (peak_lim u 0).1
  apply close hp s hs
  refine Scheme.solved_seq (D:=D) (by rw [hd];simp) hr (hv 0).1 ?_ known_ind
  intro n
  obtain ⟨hot,hlt⟩ := omega_ot hr.ot (hv 0).1 (n+1)
  refine ⟨_,?_,hot,(Nested.increasing (hv 0).1 (Nat.lt_succ_self n)).le,hlt⟩
  rw [(hv _).2,(peak_lim _ _).2] at hot ⊢
  rw [hd,h.expand_panel]
  exact (h.run a' hl' (n+2)).known hc s hb hot

theorem next (h : Row S u) : Row (addLeaf S) (app u (Om two)) := by
  refine ⟨fun d => (h.pre d).join (leaf _),?_,?_,fun a' hl => h.inner_next a' hl,h.outer_next⟩
  · intro d
    rw [addLeaf,addLeaf,← h.shift d]
    simp [Groups.lift_shift,TRIO.shiftr01]
  rw [amount,← app_assoc]
  intro q hq
  rw [summands_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact h.high q hq
  rw [List.mem_singleton.mp hq];exact le_rfl

end Row

def repeated (k d : Nat) := many [(d+1,2,0)] k

theorem rows (k : Nat) : Row (repeated k) (mulT (Om two) k) := by
  induction k with
  | zero =>
    have h : repeated 0 = fun _ => [] := by funext d;rfl
    rw [h];exact zero
  | succ k ih =>
    have he : repeated (k+1) = Row.addLeaf (repeated k) := by
      funext d;simp [repeated,many,Row.addLeaf,List.range_succ]
    have hx (n : Nat) : mulT (Om two) (n+1) = app (mulT (Om two) n) (Om two) := by
      induction n with
      | zero => exact mulT_one _ ⟨_,_,rfl⟩
      | succ n ih =>
        change app (Om two) (mulT (Om two) (n+1)) = app (app (Om two) (mulT (Om two) n)) (Om two)
        rw [ih,app_assoc]
    rw [he,hx];exact ih.next

#print axioms Row.next
#print axioms rows
end Ytosk.Inverse.Vault
