import Inverse.SpireLimits

/-! # Removing the bound on finite indices in the interior -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Levels
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Normal (omega_ot many)
open Inlay.Sub.Front (Covered)
variable {d e r : Nat} {M L A B N P : Mat} {x y u b : T} {F : T → T}
variable {c : Scope d} {a : Stage d}

def ExactRows (d : Nat) (M : Mat) (x : T) :=
  cof x = .omega ∧ ∀ (B : Mat) (n : Nat), ∃ N,
    expand (B ++ M) n = B ++ N ∧
    ∀ (a : Stage d) c, a.mem c → c.win N (fs x (natT n))

theorem duplicate (h : Path d A e F) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (ho : isOT (F x) = true)
    (ih : Below d (F x)) : ExactRows d (A ++ liftBy e M) (F x) := by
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
    have hu := ih (.mk (hw.join (.ground hv))) hi.1 hi.2
    refine ⟨hc,?_⟩
    intro B n
    refine ⟨many ((d,1,0)::(L ++ liftBy (d+1) N)) n,?_,?_⟩
    · simpa [many,N,List.append_assoc] using Levels.duplicate (r:=0) B hw ht hm hz n
    rw [hf]
    intro a c hc
    exact fun {_ _} s hb hs ho => a.copies hu.toPrefix (hu.win a) n hc s hb hs ho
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
    have hu := ih (hg.fill (Full.copies r (hw.join (.ground hv)) n).word) hi.1 hi.2
    refine ⟨_,?_,hu.win⟩
    simpa [N,List.append_assoc] using Levels.duplicate (r:=r) (B++A) hw ht hm hz n

theorem ExactRows.win (h : ExactRows d M x) (hpre : Prefix d M x) (hc : a.mem c) :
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
    have hu := hv a c hc s hb ht hi
    exact ⟨hu.seed.tree,hu.range⟩
  have hseed := c.seed s hpre (Woods.by_fs hs hr (hl 0).1 fun n => (hh n).1)
  exact ⟨hseed,Low.Range.step hs ha.1 (Low.Range.seed hseed.seed) fun n => (hh n).2⟩

theorem Single.universal (h : Single d M x) : Universal d M x := by
  induction x using WellFounded.induction wf_OT generalizing M with
  | h x ih =>
    refine ⟨h.pre,?_⟩
    intro a c hc P b s hb hs ho
    have hx := inner_ot c (b:=b) (x:=x) ho
    have recu : Below d x := fun {_ y} hy hot hl => ih y ⟨hot,hx,hl⟩ hy
    rcases h.last with ⟨rfl,rfl⟩|⟨A,e,F,hp,hf⟩
    · exact a.single hc s hb hs ho
    rcases hf with ⟨r,rfl,rfl⟩|⟨N,y,ht,hn,rfl,rfl⟩
    · cases r with
      | zero => exact cap_case hp hc recu s hb hs ho
      | succ r => exact higher hp hc (r:=r) recu s hb hs ho
    by_cases hz : col N (N.length-1) = (0,0,0)
    · exact (duplicate hp ht hn hz hx recu).win h.pre hc s hb hs ho
    exact moving hp hc ht hn hz recu s hb hs ho

theorem finite_indices (h : Word (d+1) M x) :
    Universal d ((d,1,0)::M) (Low.part x) :=
  (Single.mk h).universal

#print axioms duplicate
#print axioms Single.universal
#print axioms finite_indices
end Ytosk.Inverse.Spire
