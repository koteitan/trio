import Inverse.VaultReturnSameShield

/-! # Keep the actual matrix, the shrinking target and the route to each return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem locate_hop (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hi : entry M 2 i = 0) (hc : k ∈ CL M i)
    {w e B : T} (ot : isOT (psi w e z) = true)
    (ge : (valuation M).v i ≤ (valuation M).v k) (low : (valuation M).v k < w)
    (big : step ((valuation M).v i) B w e z ≤ argAt M k) :
    ∃ a q, (a = k ∨ a ∈ CL M k ∧ entry M 1 a = entry M 1 k ∧ entry M 2 k = 1) ∧ k ≤ a ∧ a < M.length ∧ RiseStep M i a q ∧ rk true a < rk true i ∧
      (valuation M).v a = (valuation M).v k ∧
      step ((valuation M).v i) B w e z ≤ argAt M a := by
  have child := cl_mem_children hc
  obtain ⟨ik,hk⟩ := mem_children child
  have cnt : Counted M i k := of_decide_eq_true (List.mem_filter.mp hc).2
  have rank := (h.rank _ (ik.trans hk)).2.1 _ child cnt.1 cnt.2
  have sub := (h.rank _ hk).1.trans rank
  rcases lt_trichotomy (entry M 1 k) (entry M 1 i) with lt|eq|gt
  · exact ((child_below_parent H h hh prev child sub hr lt).not_ge ge).elim
  · have hz : entry M 2 k = 0 := of_not_not fun hn => eq.le.not_gt (row_two H.std hc hn)
    have le := same_level_bound H h hh prev hi hz eq child sub hr
    exact ⟨k,0,.inl rfl,le_rfl,hk,.inl ⟨rfl,⟨child,eq.symm,hi,hz⟩,le.antisymm ge⟩,rank,rfl,big⟩
  have par := par1_of_child (mem_children_iff.mp child).2 gt
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have next (a) (ha : a < M.length) (hp : Ytosk.par M 1 a = some i)
      (hz : entry M 2 a = 0) : RiseStep M i a 1 :=
    .inr ⟨rfl,le1_par1_up (le1_self (ik.trans hk)) hp ha,
      by have := T0H10Core.par1_row_eq_succ X.r1s hp;omega,hi,hz,par_lt _ _ _ _ hp⟩
  by_cases bot : entry M 2 k = 0
  · exact ⟨k,1,.inl rfl,le_rfl,hk,next k hk par bot,rank,rfl,big⟩
  obtain ⟨a,ha,hz,mid,eq,hit⟩ := one_child_reaches H h hh
    (fun nn h' => prev nn (h'.trans rank)) child gt (by have := X.z2 k;omega)
    (rank.trans hr) ot low big
  have ca := cl_mem_children ha
  obtain ⟨ka,al⟩ := mem_children ca
  have cnt' : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
  exact ⟨a,1,.inr ⟨ha,mid,by have := X.z2 k;omega⟩,ka.le,al,next a al (par1_same_of_eq al (mem_children_iff.mp ca).2 mid par) hz,
    ((h.rank _ hk).2.1 _ ca cnt'.1 cnt'.2).trans rank,eq,hit⟩



variable {L P : List T} {y : T}

structure Visit (M : Mat) (rk : Bool → Nat → Nat) (i k a q : Nat)
    (L P : List T) (y : T) : Prop extends Crossing M rk i k a q P y where
  place : a = k ∨ a ∈ CL M k ∧ entry M 1 a = entry M 1 k ∧ entry M 2 k = 1
  part : ∃ R, L = (P ++ [y]) ++ R
  source : spArg ((valuation M).v i) z (sumN (P ++ [y])) ≤ argAt M k
  reach : spArg ((valuation M).v a) z (sumN (P ++ [y])) ≤ argAt M a

/-- Start with the actual left list, and only pass to a prefix ending at
a strict drop along this same path. -/
inductive Chase (M : Mat) (rk : Bool → Nat → Nat) (base : Nat) (initial : List T) :
    Nat → List T → Prop
  | start : Chase M rk base initial base initial
  | move {i k a q : Nat} {L P : List T} {y : T} (prev : Chase M rk base initial i L)
      (visit : Visit M rk i k a q L P y) : Chase M rk base initial a (P ++ [y])

theorem next_visit (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (small : rk true i < rk true n)
    (hi : i < M.length) (hz : entry M 2 i = 0)
    (row : Row L) (tall : ∀ e ∈ L, Tall ((valuation M).v i) e)
    (win : Outrun L (kids M i)) (hit : spArg ((valuation M).v i) z (sumN L) ≤ argAt M i) :
    ∃ k a q P y, Visit M rk i k a q L P y := by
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
  obtain ⟨a,q,place,ka,ha,next,less,value,reach⟩ :=
    locate_hop H h hh prev small hz hk hot ge low big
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
  refine ⟨k,a,q,P,psi w e z,cross,place,⟨l,ep⟩,?_,?_⟩
  · rw [row_step sub (ge.trans_lt low) (ge.trans_lt low)]
    exact big
  rw [row_step sub lower (ge.trans_lt low)]
  exact reach


#print axioms next_visit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
