import Inverse.VaultDescent

/-! # Arbitrary positive finite indices below a 310 child of 220 -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)
open Spire (Single Path)
set_option maxHeartbeats 3500000
namespace Entry
variable {V : Nat → Mat}

open Spire (ctx inner_ot)
variable {F : T → T}

def ExactRows (d : Nat) (M : Mat) (x : T) :=
  cof x = .omega ∧ ∀ (B : Mat) (n : Nat), ∃ N,
    expand (B ++ M) n = B ++ N ∧
    Works d N (fs x (natT n))

theorem duplicate (h : Spire.Path (d+1) A e F) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (ho : isOT (F x) = true)
    (ih : Smaller (F x)) : ExactRows d (A ++ liftBy e M) (F x) := by
  let N := expand M 1
  let y := evaluate N
  have hv : Tree N y := (ht.child hm 1).1
  have hx : x = app y one := Groups.successor ht hm hz
  cases h with
  | @start L u hw =>
    have hc : cof (Low.part (app u x)) = .omega := by
      rw [hx,← app_assoc];exact cof_succ_arg _ _
    have hf (n : Nat) : fs (Low.part (app u x)) (natT n) = mulT (Low.part (app u y)) n := by
      rw [hx,← app_assoc];exact fs_succ_arg one _ n
    have hi := omega_ot ho hc 1
    rw [hf,mulT,mulT,app_z_right] at hi
    have hu : All _ := ih hi.1 hi.2
    refine ⟨hc,?_⟩
    intro B n
    refine ⟨many ((d+1,1,0)::(L ++ liftBy (d+2) N)) n,?_,?_⟩
    · simpa [many,N,List.append_assoc] using Levels.duplicate (r:=0) B hw ht hm hz n
    rw [hf]
    exact many_works (.mk (hw.join (.ground hv))) hu n
  | @step k r A L G u hg hw =>
    have hc : cof (node r (app u x)) = .omega := by
      rw [hx,← app_assoc];exact cof_succ_arg _ _
    have hl := hg.seq (by simp [node]) hc
    have hf (n : Nat) : fs (G (node r (app u x))) (natT n) = G (mulT (node r (app u y)) n) := by
      rw [(hl _).2,hx,← app_assoc,node,fs_succ_arg];rfl
    refine ⟨(hl 0).1,?_⟩
    intro B n
    have hi := omega_ot ho (hl 0).1 n
    rw [hf] at hi ⊢
    have hu := ih hi.1 hi.2 (hg.fill (Full.copies r (hw.join (.ground hv)) n).word)
    refine ⟨_,?_,hu⟩
    simpa [N,List.append_assoc] using Levels.duplicate (r:=r) (B++A) hw ht hm hz n

theorem ExactRows.win (h : ExactRows d M x) (hpre : Prefix (d+1) M x) {c : Scope (d+1)} (hc : Open c x) :
    c.win M x := by
  intro P b s hb hs ho
  obtain ⟨ha,_,hr⟩ := c.data s hpre hs ho
  have hn : x ≠ z := by intro he;have hh := h.1;rw [he] at hh;contradiction
  have hl := c.lim b hn h.1
  have hh (n : Nat) : Covered P (expand (P ++ c.part M) n) (fs (c.val b x) (natT n)) := by
    obtain ⟨N,hN,hv⟩ := h.2 (c.leftM P) n
    rw [← ctx,← ctx] at hN
    have ht : standard (expand (P ++ c.part M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    have hi := (omega_ot (show isOT (c.val b x) = true from ho) (hl 0).1 n).1
    rw [(hl n).2] at hi ⊢
    rw [hN] at ht ⊢
    have hu := hv c (hc.lower (omega_ot (inner_ot c (b:=b) (x:=x) ho) h.1 n).2.le) s hb ht hi
    exact ⟨hu.seed.tree,hu.range⟩
  have hseed := c.seed s hpre (Woods.by_fs hs hr (hl 0).1 fun n => (hh n).1)
  exact ⟨hseed,Low.Range.step hs ha.1 (Low.Range.seed hseed.seed) fun n => (hh n).2⟩

theorem all_indices (x : T) : All x := by
  induction x using WellFounded.induction wf_OT with
  | h x ih =>
    intro d M h c hc P b s hb hs ho
    have hx := inner_ot c (b:=b) (x:=x) ho
    have recu : Smaller x := fun {_} hot hl => ih _ ⟨hot,hx,hl⟩
    rcases h.last with ⟨rfl,rfl⟩|⟨A,e,F,hp,hf⟩
    · have hi : Insert (fun i => [(i+1,1,0)]) (Om one) := by
        intro S U u v h g
        exact g.extend.insert h
      exact hc le_rfl hi s hb hs ho
    rcases hf with ⟨r,rfl,rfl⟩|⟨N,y,ht,hn,rfl,rfl⟩
    · cases r with
      | zero => exact cap_case hp hc recu s hb hs ho
      | succ r => exact higher hp hc (r:=r) recu s hb hs ho
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact (duplicate hp ht hn hz hx recu).win h.pre hc s hb hs ho
    exact moving hp hc ht hn hz recu s hb hs ho

theorem forest (hV : ∀ i, Word (i+2) (V i) x)
    (sV : ∀ i, liftBy 1 (V i) = V (i+1)) (g : Entry U v) :
    Entry (join U (fun i => (i+1,1,0)::V i)) (app v (node 0 x)) := by
  apply insert_all (fun i => .mk (hV i)) _ (all_indices _) g
  intro i
  dsimp only
  rw [← sV i]
  simp [lift_shift,TRIO.shiftr01]

#print axioms all_indices
#print axioms forest
end Entry
end Ytosk.Inverse.Vault

