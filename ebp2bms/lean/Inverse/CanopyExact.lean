import Inverse.CanopySup

/-! # Translating a fundamental sequence before or after copying a successor -/
namespace Ytosk.Inverse.Canopy
open T Forest Graft
open Stack (Tree)
open Mountain (Cargo repeated)
open Principal (standard)
open Googology.Notation.ExBuchholz
variable {S : Cargo} {x : T} {M : Mat} {L : List T}

def Bounded (S : Cargo) := ∀ p ∈ S, p.2 ≤ Arch.ceiling

theorem bits_eq (ht : Tree M x) (hl : x ≤ Arch.ceiling) : bits x = M := by
  have hb := bits_tree ht.data.2.2.ot hl
  have hr := (Woods.tree_rank (D:=⟨_,hb.data.1,hb.data.2.1⟩) hb).trans
    (Woods.tree_rank (D:=⟨_,ht.data.1,ht.data.2.1⟩) ht).symm
  exact congrArg Subtype.val (Common.injective hr)

theorem Good.run (h : Good S) (hb : Bounded S) :
    run? (writeTerm (target S)) = some (trunk S) := by
  by_cases hn : S = []
  · subst S
    apply extends_old
    apply Arch.run_iff.mpr
    have hs : standard (trunk []) := Locate.accepts_iff.mp (by decide)
    refine ⟨hs.1,hs.2,fun e => ?_,?_⟩
    · exact (show Search.lex Arch.summit.1 (trunk []) ≠ true by decide) (Search.lex_iff.mpr e)
    rw [read_write]
    exact evaluate_val hs.1 hs.2
  have he : pairs (S.map Prod.snd) = S := by
    rw [pairs,List.map_map]
    refine Eq.trans ?_ (List.map_id S)
    apply List.map_congr_left
    intro p hp
    exact Prod.ext (bits_eq (h.pos p hp).1 (hb p hp)) rfl
  have hv : Valid (S.map Prod.snd) := by
    refine ⟨by simpa using hn,?_,?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨ht,hm⟩ := h.pos p hp
      exact ⟨ht.data.2.2.ot,fun e => not_lt_z _ (e ▸ (ht.child hm 0).2),hb p hp⟩
    have hh := Grove.Diagonal.sorted_of_ot (S:=raised S) (isOT_arg h.root)
    rw [Grove.Diagonal.Sorted,raised,List.pairwise_map] at hh
    rw [List.pairwise_map]
    exact hh.imp fun {p q} hp => le_of_not_gt fun hl =>
      (not_lt_of_ge hp) ((app_lt_app_left_iff Lift.W).mpr hl)
  apply extends_new
  rw [read_write]
  refine convert_iff.mpr ⟨_,hv,?_,?_⟩
  · rw [← target_pairs,he]
  rw [output,he]

theorem commute (h : Good (S ++ [(M,x)])) (hb : Bounded (S ++ [(M,x)]))
    (hz : col M (M.length-1) = (0,0,0)) (n : Nat) (hn : n = 0 ∨ x ≠ one) :
    run? (writeTerm (fs (target (S ++ [(M,x)])) (natT n))) =
      some (expand (trunk (S ++ [(M,x)])) n) := by
  obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := h.pos _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨hc,hf⟩ := repeat_fs S ht hm hz
  rw [hf,repeat_step S ht hm hz]
  have hu : Bounded S := fun _ hp => hb _ (List.mem_append_left _ hp)
  rcases hn with rfl|he
  · simpa [repeated] using h.left.run hu
  have hm' : expand M 1 ≠ [] := by
    intro e
    have hh := Groups.successor ht hm hz
    rw [e] at hh
    exact he hh
  have ho := (Normal.omega_ot h.root hc n).1
  change isOT (fs (target (S ++ [(M,x)])) (natT n)) = true at ho
  rw [hf] at ho
  apply Good.run ⟨h.pos.left.join (Positive.repeat (ht.child hm 1).1 hm' _),ho⟩
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact hu p hp
  rw [(List.mem_replicate.mp hp).2]
  exact (ht.child hm 1).2.le.trans (hb _ (List.mem_append_right _ List.mem_cons_self))

theorem input_commute (h : Valid (L ++ [x]))
    (hz : col (bits x) ((bits x).length-1) = (0,0,0)) (n : Nat) (hn : n = 0 ∨ x ≠ one) :
    run? (writeTerm (fs (input (L ++ [x])) (natT n))) =
      some (expand (output (L ++ [x])) n) := by
  have hg := good h.data.1 h.data.2.1 h.data.2.2
  have hb : Bounded (pairs (L ++ [x])) := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
    exact (h.2.1 y hy).2.2
  rw [← target_pairs,output]
  simp only [pairs,List.map_append,List.map_cons,List.map_nil] at hg hb ⊢
  exact commute hg hb hz n hn

theorem successor_commutes {y : T} (h : Valid (L ++ [app y one])) (hy : y ≠ z) (n : Nat) :
    run? (writeTerm (fs (input (L ++ [app y one])) (natT n))) =
      some (expand (output (L ++ [app y one])) n) := by
  have hne : app y one ≠ one := by
    cases y with
    | z => contradiction
    | psi a b c => cases c <;> simp [app,one]
  apply input_commute h _ n (.inr hne)
  have hh := h.2.1 (app y one) (List.mem_append_right _ List.mem_cons_self)
  have ht := bits_tree hh.1 hh.2.2
  have hm : bits (app y one) ≠ [] := by
    intro e
    rw [e] at ht
    exact hh.2.1 ht.eval.symm
  by_contra he
  have hc := (Tower.limit_cof ht hm he).2
  rw [cof_app _ (show one ≠ z by decide)] at hc
  exact (show cof one ≠ .omega by decide) hc

theorem last_one (h : Valid (L ++ [one])) (n : Nat) :
    fs (input (L ++ [one])) (natT n) <
        evaluate (expand (output (L ++ [one])) (n+1)) ∧
    evaluate (expand (output (L ++ [one])) (n+1)) <
        fs (input (L ++ [one])) (natT (n+1)) := by
  have hg := good h.data.1 h.data.2.1 h.data.2.2
  have hs := h.result.1
  have he : bits one = [(0,0,0)] := by
    have hh : standard [(0,0,0)] := Locate.accepts_iff.mp (by decide)
    have hb : Arch.segment.run? (writeTerm one) = some [(0,0,0)] := by
      refine Arch.run_iff.mpr ⟨hh.1,hh.2,fun e => ?_,?_⟩
      · exact (show Search.lex Arch.summit.1 [(0,0,0)] ≠ true by decide) (Search.lex_iff.mpr e)
      rw [read_write];exact evaluate_val hh.1 hh.2
    rw [bits,hb];rfl
  rw [← target_pairs,output]
  simp only [output,pairs,List.map_append,List.map_cons,List.map_nil,he] at hg hs ⊢
  let S := pairs L
  have ht : Tree [(0,0,0)] one := he ▸ bits_tree (x:=one) (by decide) (by decide)
  have hf := (repeat_fs S ht (by decide) (by decide)).2
  have hc : expand (trunk (S ++ [([(0,0,0)],one)])) (n+1) = branch S n := by
    rw [repeat_step S ht (by decide) (by decide),trunk,entries_app,entries_repeat]
    change trunk S ++ Normal.many (Port.core 1 0) (n+1) = _
    have heq (k : Nat) : Normal.many (Port.core 1 0) k = March.chain 1 0 k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [March.chain_end,← ih];simp [Normal.many,List.range_succ]
    rw [heq];rfl
  have hh : standard (branch S n) := hc ▸ (show standard (expand (trunk
    (S ++ [([(0,0,0)],one)])) (n+1)) from ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩)
  change Good (S ++ [([(0,0,0)],one)]) at hg
  change fs (target (S ++ [([(0,0,0)],one)])) _ < evaluate (expand (trunk
    (S ++ [([(0,0,0)],one)])) _) ∧ evaluate (expand (trunk
    (S ++ [([(0,0,0)],one)])) _) < fs (target (S ++ [([(0,0,0)],one)])) _
  rw [hc,hf,hf,(hg.left.branch_roots n hh).value hh.1 hh.2]
  exact branch_between S n

#print axioms last_one
#print axioms successor_commutes
#print axioms Good.run
#print axioms input_commute
end Ytosk.Inverse.Canopy
