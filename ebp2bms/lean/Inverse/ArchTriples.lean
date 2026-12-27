import Inverse.ArchPath

/-! # The limit at the last triple -/
namespace Ytosk.Inverse.Arch
open T Levels Forest 
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Grove.Peak (top)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

def triples (h r d : Nat) := train d r (start h) []
def stage (h r i n : Nat) := chain (i+1) (r+1) ⟨h,n+2⟩ ++ [(i+1,r+2,1)]

theorem triples_eq (h r d : Nat) : triples h r d = many (top r d) h := by
  simp [triples,train,chain,start,March.chain,row]

theorem triples_next (h r d : Nat) :
    triples (h+1) r d = triples h r d ++ top r d := by
  rw [triples_eq,triples_eq];simp [many,List.range_succ]

theorem triples_mass (h : Nat) : Mass (mulT threshold (h+1)) := by
  refine ⟨isOT_arg (triples_root _),?_,?_⟩
  · rw [mulT];exact (Mountain.upper_ge _).trans (le_app_self _ _)
  intro q hq;rw [summands_mulT ⟨_,_,rfl⟩ _ _ hq];exact Mountain.upper_ge _

theorem stage_eq (h n : Nat) :
    fs (mulT threshold (h+1)) (natT (n+2)) = amount (inc ⟨h,n+1⟩) := by
  rw [mulT_succ',fs_app _ (by decide),Grove.Peak.sequence];rfl

theorem initial (r h : Nat) :
    Grove.Top r (triples (h+1) (r+1)) (mulT threshold (h+1)) := by
  refine ⟨?_,fun d e => train_shift d e _ _ _,fun d n => train_lift d n _ _ _,
    to_node (triples_root _) _,?_⟩
  · intro d j
    rw [triples,train,show row d (r+1) [] = [] from rfl,List.append_nil]
    exact chain_floor d _ _
  intro d M y hr ho
  have he : cost (start (h+1)) [] = mulT threshold (h+1) := (cost_nil _).trans (amount_start _)
  rw [← he] at ho ⊢
  exact read_mark hr (Bundle.nil (g:=z)).toPacket (.inl rfl) ho (.inl (Nat.succ_ne_zero _))

theorem limit (r h : Nat) :
    Grove.Limit r (triples (h+1) (r+1)) (mulT threshold (h+1)) (fun n => n+2) (stage h r) := by
  refine ⟨initial _ _,?_,?_⟩
  · rw [mulT_succ',cof_app _ (by decide)];rfl
  intro n
  refine ⟨by omega,.inr ⟨mass_high (triples_mass _) _,?_⟩,?_⟩
  · rw [stage_eq];exact mass_high (mult_mass _) _
  intro d
  refine ⟨n+1,by omega,fun P => ?_⟩
  have he (M : Mat) : P ++ block r d M = P ++ [(d,r+1,0)] ++ M := by simp [block]
  rw [he,he,triples_next,← List.append_assoc]
  refine ⟨[(d+1,r+2,1)],[(d+2,r+2,0)],?_,?_⟩
  · rw [Grove.Peak.expand_top,triples_eq]
    simp only [stage,chain,List.append_assoc]
  rw [Grove.Peak.expand_top,March.chain_end _ _ (n+2),triples_eq]
  simp only [stage,chain,List.append_assoc];rfl

theorem stage_body (g : T) (r h i n : Nat) :
    Body g (idx r) (i+1) (stage h r i n) (fs (mulT threshold (h+1)) (natT (n+2))) := by
  rw [stage_eq]
  exact (suppressed g (i+1) r ⟨h,n+1⟩).body

#print axioms limit
#print axioms stage_body
end Ytosk.Inverse.Arch

