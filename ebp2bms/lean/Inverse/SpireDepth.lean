import Inverse.SpireStage

/-! # Passing the induction hypothesis on certified matrices to the next depth -/
namespace Ytosk.Inverse.Spire.Stage
open T Forest Graft Groups Levels
open Stack (Tree Roots)
open Principal (standard)
open Normal (many omega_ot)
open BMRank (rank)
open Inlay.Sub.Front (Covered)
variable {d : Nat} {M L P : Mat} {x y b : T} {a : Stage d}

namespace Stem
variable (v : a.Stem)
theorem repeat_ground (B : Mat) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) :
    expand (B ++ v.branch M) n = B ++ many (v.branch (expand M 1)) n := by
  have he : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hw : Badge.Floor (d+1) (v.left ++ liftBy (d+1) (expand M 1)) := by
    intro i hi
    exact Canopy.floor_app v.pre.floor (Deep.ground (ht.child hm 1).1 (d+1)).shape.lower hi
  rw [many,branch,branch,← Badge.repeat_at (d:=d) (r:=0) B hw n]
  conv_lhs => rw [he]
  simp [lift_shift,TRIO.shiftr01,List.append_assoc]

theorem add_all {D : trio.State} (ht : Tree D.1 x) : Adds v D.1 x := by
  induction D using WellFounded.induction bm4_wf.transGen generalizing x with
  | h D ih =>
    intro c hc₀ P b s hb hs ho
    by_cases hm : D.1 = []
    · have hx : x = z := by rw [← ht.eval,hm];rfl
      rw [hx,item,app_z_right] at ho ⊢
      rw [hm,branch,lift_nil,List.append_nil] at hs ⊢
      exact v.base c hc₀ s hb hs ho
    let A := P ++ (c.part (branch v D.1))
    let y := c.val b (item v x)
    let E : trio.State := ⟨A,hs⟩
    have hpre := v.block ht
    obtain ⟨ha,_,hr⟩ := c.data s hpre hs ho
    by_cases hz : col D.1 (D.1.length-1) = (0,0,0)
    · let N := expand D.1 1
      let u := evaluate N
      have ht' := (ht.child hm 1).1
      have h' : Adds v N u := ih (trio.step D 1) (.single ⟨hm,1,rfl⟩) ht'
      have hc : cof (item v x) = .omega := by
        rw [item,Low.part,Groups.successor ht hm hz,← app_assoc];exact cof_succ_arg _ _
      have hf (n : Nat) : fs y (natT n) = c.val b (mulT (item v u) n) := by
        unfold y
        rw [(c.lim b (by simp [item,Low.part]) hc n).2,item,Low.part,Groups.successor ht hm hz,← app_assoc,fs_succ_arg];rfl
      have hy : cof y = .omega := (c.lim b (by simp [item,Low.part]) hc 0).1
      have hex (n : Nat) : expand A n = P ++ (c.part (many (branch v N) n)) := by
        have hh := v.repeat_ground (P ++ (c.f.fixed ++ c.left)) ht hm hz n
        simpa [A,Scope.part,branch,many,N,List.append_assoc] using hh
      have hh (n : Nat) : Covered P (expand A n) (fs y (natT n)) := by
        have hv : standard (expand A n) := (trio.step E n).2
        have hi := (omega_ot (show isOT y = true from ho) hy n).1
        rw [hf] at hi ⊢
        rw [hex] at hv ⊢
        have hu := a.copies (v.block ht') h' n hc₀ s hb hv hi
        exact ⟨hu.seed.tree,hu.range⟩
      have hv := c.seed s hpre (Woods.by_fs hs hr hy fun n => (hh n).1)
      exact ⟨hv,Low.Range.step hs ha.1 (Low.Range.seed hv.seed) fun n => (hh n).2⟩
    obtain ⟨hx,hc⟩ := Tower.limit_cof ht hm hz
    have hl (n : Nat) : cof (item v x) = .omega ∧
        fs (item v x) (natT n) = item v (fs x (natT n)) := by
      have hco : cof (app v.value x) = .omega := by rw [cof_app _ hx,hc]
      have hs := Normal.omega_psi one hco n
      rw [fs_app _ hx] at hs;exact hs
    have hv := c.lim b (by simp [item,Low.part]) (hl 0).1
    have hA (M : Mat) : P ++ (c.part (branch v M)) = (P ++ c.part ((d,1,0)::v.left)) ++ liftBy (d+1) M := by
      simp [Scope.part,branch,List.append_assoc]
    have hh : Scheme.Solved P (Covered P) E y := by
      refine Scheme.moving_solved ⟨Nat.succ_pos _,(hv 0).1,?_⟩ ht hm hz (hA _) hr
        (fun _ _ _ h _ => h.1)
      intro n N hn
      have hi := omega_ot ht.data.2.2.ot hc (n+1)
      let B : trio.State := ⟨N,hn.data.1,hn.data.2.1⟩
      have hlt : rank B < rank D := (Woods.tree_lt hn ht).mpr hi.2
      have ha' : Adds v N (fs x (natT (n+1))) := ih B (BMRank.rank_lt_iff.mp hlt) hn
      have hs' : standard (P ++ (c.part (branch v N))) := by
        rw [hA];exact Woods.down (d+1) (Nat.succ_pos _) _ ((hA D.1) ▸ hs) hlt.le
      have ht' := (omega_ot (show isOT y = true from ho) (hv 0).1 (n+1)).1
      unfold y at ht' ⊢
      rw [(hv _).2,(hl _).2] at ht' ⊢
      rw [← hA]
      have hu := ha' c hc₀ s hb hs' ht'
      exact ⟨hu.seed.tree,hu.range⟩
    have hseed := c.seed s hpre hh.1
    refine ⟨hseed,?_⟩
    intro B hc' hp hu
    rcases (Criterion.lex_le (A:=B) (B:=E) hu).eq_or_lt with e|e
    · rw [Common.injective e]
      exact ⟨by unfold Certified;rw [hh.1.eval];exact hh.1,hseed.seed.argOT⟩
    obtain ⟨C,h₁,_,_,h',_⟩ := hh.2 B hc'.1 hp e
    exact h'.2 B hc' hp (Criterion.not_lex h₁)

end Stem

/-- Every depth admits the same two operations as the previous one. -/
def deeper (a : Stage d) : Stage (d+1) where
  mem g := ∃ (c : Scope d) (v : a.Stem), a.mem c ∧ g = c.child v.pre
  fill := by
    rintro _ ⟨c,v,hc,rfl⟩ M x ht
    let D : trio.State := ⟨M,ht.data.1,ht.data.2.1⟩
    rw [Scope.child_win]
    exact fun {_ _} s hb hs ho => v.add_all (D:=D) ht c hc s hb hs ho
  grow := by
    rintro L x h hw _ ⟨c,v,hc,rfl⟩
    let w : a.Stem := {
      left := v.left ++ L
      value := app v.value x
      pre := v.pre.join h
      base := by
        intro g hg
        exact (g.child_win v.pre).mp (hw _ ⟨g,v,hg,rfl⟩) }
    refine ⟨c.child w.pre,⟨c,w,hc,rfl⟩,?_⟩
    intro M y hm
    rw [Scope.child_win] at hm ⊢
    simp only [w,List.append_assoc,app_assoc] at hm
    exact fun {_ _} s hb hs ho => hm s hb hs ho

#print axioms Stem.add_all
#print axioms deeper
end Ytosk.Inverse.Spire.Stage
