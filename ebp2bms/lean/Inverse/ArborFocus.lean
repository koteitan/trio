import Inverse.ArborLimit

namespace Ytosk.Inverse.Arbor
open Fan (to_node mass_one sky_eq)
open Weak.Upper (threshold)
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat}{m : Count} {A B C L R M N P : Mat}
variable {S U : Cargo}
open Nested (upper_mono app_lt)
open Deep (nat_lt)

inductive Ending (g : T) (s d : Nat) : Mat → T → Prop
  | initial {F : Nat → Mat} {y : T} {J : Nat → Nat} {Q : Nat → Nat → Mat} :
      Grove.Limit s F y J Q → (∀ i n, Body g (idx s) (i+1) (Q i n) (fs y (natT (J n)))) →
      Ending g s d (F (d+1)) y
  | ridgeCase {m : Count}{k : Nat} : Ending g s d (face (d+1) s m k) (snow m k)
  | tag {m : Count} {S : Cargo} : Bundle g m s S → allowed m S → Ending g s d (train (d+1) (s+1) m S ++ [(d+1,s+2,1)]) (app (cost m S) Lift.W)
  | wall {M : Mat} {y : T} : Wall g (idx s) (d+1) M y → Ending g s d M y
  | empty : Ending g s d [] z
  | branch {k e : Nat} {A : Mat} {y : T} : Branch g k (idx s) (d+1) A e y → k < s+1 →
      Ending g s d (A ++ [(e,k+1,0)]) y
  | active {M : Mat} {y : T} : Active g s d (block s d M) y → Ending g s d M y
  | changing {A M : Mat} {e : Nat} {x y : T} : Changing g (idx s) (d+1) A e x y → Tree M x → M ≠ [] →
      col M (M.length-1) ≠ (0,0,0) → Ending g s d (A ++ liftBy e M) y
  | tip {M : Mat} {y : T} : Tip g s d M y → Ending g s d M y
  | repeating {M : Mat} {y : T} : Repeating g (idx s) (d+1) M y → Ending g s d M y

open Canopy (entries total Good piece fruit)
open Mountain (repeated upper_limit upper_succ upper_fs)

theorem blocks_body (g : T) (d r : Nat) (hg : Good S) :
    Body g (idx r) d (entries d (r+1) S) (total S) := by
  let m := start ⟨S,hg⟩
  have hh := ((Bundle.nil (g:=g) (r:=r) (m:=m)).run (d:=d) (.inl rfl)).body
  rw [cost_nil,amount_start] at hh
  simpa [train,chain,start,March.chain,row,m] using hh

theorem empty_copies (g : T) (hg : Good S) (d r n : Nat) :
    ∃ R, Body g (idx r) d R (total (S ++ repeated [] z (n+2))) ∧
      Mass (total (S ++ repeated [] z (n+2))) ∧
      R = entries d (r+1) (S ++ repeated [] z (n+2)) ++ [(d,r+2,1)] := by
  let m : Count := ⟨⟨S,hg⟩,n+1⟩
  have he : total (S ++ repeated [] z (n+2)) = amount (inc m) := by
    rw [Canopy.total_app,Canopy.total_repeat,show fruit z = ridge by rw [fruit,app_z_right];rfl]
    rfl
  rw [he]
  refine ⟨_,(suppressed g d r m).body,mult_mass m,?_⟩
  have heq (k : Nat) : many (Port.core d (r+1)) k = March.chain d (r+1) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [March.chain_end,← ih];simp [many,List.range_succ]
  rw [Canopy.entries_app,Canopy.entries_repeat,show piece d (r+1) [] = Port.core d (r+1) by rw [Canopy.piece_eq,lift_nil,List.append_nil],heq]
  rfl

theorem blocks_wall (g : T) (d r : Nat) (hg : Good (S ++ [(M,x)]))
    (ht : Tree M x) (hm : M ≠ []) (hz : col M (M.length-1) = (0,0,0)) :
    Wall g (idx r) d (entries d (r+1) (S ++ [(M,x)])) (total (S ++ [(M,x)])) := by
  have hc : cof (total (S ++ [(M,x)])) = .omega := by
    rw [Canopy.add,fruit,Groups.successor ht hm hz,← app_assoc]
    exact (upper_succ _ _).cof
  have hf (n : Nat) : fs (total (S ++ [(M,x)])) (natT n) =
      total (S ++ repeated (expand M 1) (evaluate (expand M 1)) n) := by
    rw [Canopy.add,fruit,Groups.successor ht hm hz,← app_assoc,upper_fs,Canopy.total_app,
      Canopy.total_repeat];rfl
  have he (P : Mat) (n : Nat) : expand (P ++ entries d (r+1) (S ++ [(M,x)])) n =
      P ++ entries d (r+1) (S ++ repeated (expand M 1) (evaluate (expand M 1)) n) := by
    rw [Canopy.snoc,← List.append_assoc,Canopy.piece_step _ _ _ ht hm hz,
      Canopy.entries_app,Canopy.entries_repeat,List.append_assoc]
  refine ⟨hc,Nested.increasing hc,fun n => ?_⟩
  by_cases hn : expand M 1 = []
  · rw [hn,show evaluate [] = z from rfl] at he hf
    obtain ⟨R,hr,hv,heq⟩ := empty_copies g hg.left d r n
    refine ⟨n+2,R,by omega,by rw [hf];exact hr,.inr ⟨mass_high (hg.mass (by simp)) _,
      by rw [hf];exact mass_high hv _⟩,n+1,by omega,fun P => ?_⟩
    refine ⟨[(d,r+2,1)],[(d+1,r+2,0)],?_,?_⟩
    · rw [heq,he,List.append_assoc]
    rw [he,heq,repeated,List.replicate_succ',← List.append_assoc S,Canopy.snoc]
    simp [repeated,piece,Canopy.inside,lift_shift,TRIO.shiftr01]
  let U := S ++ repeated (expand M 1) (evaluate (expand M 1)) (n+2)
  have hu : Good U := by
    refine ⟨hg.left.pos.join (Canopy.Positive.repeat (ht.child hm 1).1 hn _),?_⟩
    have ho := (omega_ot hg.root (Canopy.repeat_fs S ht hm hz).1 (n+2)).1
    change isOT (fs (Canopy.target (S ++ [(M,x)])) _) = true at ho
    rw [(Canopy.repeat_fs S ht hm hz).2] at ho
    exact ho
  refine ⟨n+2,entries d (r+1) U,by omega,by rw [hf];exact blocks_body _ _ _ hu,
    .inr ⟨mass_high (hg.mass (by simp)) _,by rw [hf];exact mass_high (hu.mass (by simp [U,repeated])) _⟩,
    n+1,by omega,fun P => ?_⟩
  refine ⟨[],piece d (r+1) (expand M 1),by rw [he,List.append_nil],?_⟩
  rw [he,repeated,List.replicate_succ',← List.append_assoc S,Canopy.snoc,List.append_assoc];rfl

theorem blocks_end (g : T) (d r : Nat) (hg : Good S) :
    Ending g r d (entries (d+1) (r+1) S) (total S) := by
  induction S using List.reverseRecOn with
  | nil => exact .empty
  | append_singleton S p _ =>
    obtain ⟨M,x⟩ := p
    obtain ⟨ht,hm⟩ : Tree M x ∧ M ≠ [] := hg.pos _ (List.mem_append_right _ List.mem_cons_self)
    by_cases hz : col M (M.length-1) = (0,0,0)
    · exact .wall (blocks_wall _ _ _ hg ht hm hz)
    have hc := (Tower.limit_cof ht hm hz).2
    have hh := upper_limit (total S) (show cof (app Lift.W x) = .omega by
      rw [cof_app _ (show x ≠ z from fun e => by rw [e] at hc;contradiction),hc])
    rw [Canopy.snoc,Canopy.piece_eq,← List.append_assoc]
    refine .changing ⟨by omega,by rw [Canopy.add];exact hh.1,?_,?_⟩ ht hm hz
    · intro n
      have ho := isOT_arg hg.root
      rw [Canopy.add,fruit] at ho ⊢
      rw [hh.2]
      apply Mountain.stable_upper _ (by simp [upper]) _ ho
      intro q hq
      exact ⟨_,List.mem_singleton.mp hq⟩
    intro n N hv
    have hn : N ≠ [] := by
      rintro rfl
      exact Normal.omega_pos hc (n+1) hv.eval.symm
    have hf : fs (total (S ++ [(M,x)])) (natT (n+2)) =
        total (S ++ [(N,fs x (natT (n+2)))]) := by
      rw [Canopy.add,fruit,hh.2,fs_app _ (show x ≠ z from fun e => by rw [e] at hc;contradiction),Canopy.add];rfl
    have ho := (omega_ot hg.root (Canopy.limit_fs S M hc).1 (n+2)).1
    change isOT (fs (Canopy.target (S ++ [(M,x)])) _) = true at ho
    rw [(Canopy.limit_fs S M hc).2,Canopy.target_eq] at ho
    have hg' : Good (S ++ [(N,fs x (natT (n+2)))]) :=
      ⟨hg.left.pos.snoc hv hn,by change isOT (Canopy.target _) = true;rw [Canopy.target_eq];exact ho⟩
    rw [hf,List.append_assoc,← Canopy.piece_eq,← Canopy.snoc _ _ _ _ (fs x (natT (n+2)))]
    exact blocks_body _ _ _ hg'

#print axioms blocks_end

end Ytosk.Inverse.Arbor
