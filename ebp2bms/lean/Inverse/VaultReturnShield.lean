import Inverse.VaultReturnTall

/-! # Reducing arbitrarily nested rewrites to a single local comparison of children -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



/-- Only the first unequal term matters here. The next root is selected
by a counted child in the smaller tail. -/
structure Crossing (M : Mat) (rk : Bool → Nat → Nat) (i k a q : Nat)
    (P : List T) (y : T) : Prop where
  child : k ∈ CL M i
  next : RiseStep M i a q
  later : k ≤ a
  size : a < M.length
  smaller : rk true a < rk true i
  value : (valuation M).v a = (valuation M).v k
  ge : (valuation M).v i ≤ (valuation M).v a
  drop : ∃ x R, kids M i = P ++ x::R ∧ x < y ∧ (valuation M).o k ∈ x::R
  sorted : Row (P ++ [y])
  tall : ∀ e ∈ P ++ [y], Tall ((valuation M).v i) e ∧ Tall ((valuation M).v a) e

def Shield (M : Mat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {i k a q P y}, rk true i < r → Crossing M rk i k a q P y →
    Outrun (P ++ [y]) (kids M a)

theorem RiseStep.bottom (f : RiseStep M i a q) : entry M 2 a = 0 := by
  rcases f with ⟨_,f,_⟩|⟨_,f⟩ <;> exact f.bottom

theorem Shield.protect (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (safe : Shield M rk r) (prior : Before M p rk (rk true i)) (le : r ≤ rk true n)
    {L : List T} (hr : rk true i < r) (hi : i < M.length) (hz : entry M 2 i = 0)
    (row : Row L) (tall : ∀ e ∈ L, Tall ((valuation M).v i) e)
    (win : Outrun L (kids M i)) :
    argAt M i < spArg ((valuation M).v i) z (sumN L) := by
  suffices ∀ m, ∀ i L, rk true i < m → Before M p rk (rk true i) → rk true i < r → i < M.length → entry M 2 i = 0 →
      Row L → (∀ e ∈ L, Tall ((valuation M).v i) e) → Outrun L (kids M i) →
      argAt M i < spArg ((valuation M).v i) z (sumN L) from
    this r i L hr prior hr hi hz row tall win
  intro m
  induction m with
  | zero => intro _ _ h';omega
  | succ m ih =>
    intro i L bound prev rank hi hz row tall win
    by_contra! hit
    have small := rank.trans_le le
    have right : Row (kids M i) :=
      ⟨List.forall_mem_map.mpr (output h hh hi small).2,hh _ hi small⟩
    obtain ⟨P,l,R,w,e,x,u,b,el,er,lt,hm,ge,low,big⟩ :=
      win.rewrite (V:=(valuation M).v i) row right hit
    have member : psi u b z ∈ kids M i := by rw [er];exact List.mem_append_right _ hm
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp member
    have child := cl_mem_children hk
    have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hk).2
    have hk' := (h.rank _ hi).2.1 _ child cnt.1 cnt.2
    have ho := (output h hh (mem_children child).2 (hk'.trans small)).1
    rw [eq] at ho
    obtain ⟨rfl,rfl,_⟩ := psi.inj ho
    have ep : L = (P ++ [psi w e z]) ++ l := by simp [el]
    rw [ep] at row tall
    have sub := initial_row row
    have hot := (sub.1 _ (List.mem_append_right _ List.mem_cons_self)).1
    obtain ⟨a,q,ka,ha,next,less,value,reach⟩ :=
      hop_of_step H h hh prev small hz hk hot ge low big
    have change := child_increment H h hh prev small hz hk ge
    have lower : (valuation M).v a < w := value.trans_lt low
    have cross : Crossing M rk i k a q P (psi w e z) := by
      refine ⟨hk,next,ka,ha,less,value,ge.trans_eq value.symm,
        ⟨x,R,er,lt,by rw [eq];exact hm⟩,sub,?_⟩
      intro t ht
      have ht' := tall t (List.mem_append_left _ ht)
      refine ⟨ht',ht'.change (row_level sub lower _ ht) ?_⟩
      rw [value]
      exact change
    have stop := ih a _ (by omega) (fun nn h' => prev nn (h'.trans less)) (less.trans rank) ha next.bottom sub
      (fun _ ht => (cross.tall _ ht).2) (safe rank cross)
    rw [row_step sub lower (ge.trans_lt low)] at stop
    exact stop.not_ge reach


#print axioms Shield.protect
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
