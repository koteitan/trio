import Inverse.VaultReturnClosedFix

/-! # Transport internal references and evaluations along a chain of matched prefixes -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure BranchMap (P N : Mat) (i d : Nat) (V U : T) : Prop where
  size : N.length = P.length+d
  kids : ∀ x, i < x → x < P.length → children N (x+d) = (children P x).map (· + d)
  cl : ∀ x, i < x → x < P.length → CL N (x+d) = (CL P x).map (· + d)
  bump : ∀ x, i < x → x < P.length → ∀ k ∈ children P x, col P k = Ytosk.bump P x →
    col N (k+d) = Ytosk.bump N (x+d)
  jump : ∀ x, i < x → x < P.length → ∀ k, i ≤ k → upg P x = some k → upg N (x+d) = some (k+d)
  pos : ∀ x, i < x → x < P.length → entry P 1 x ≠ 0 → entry N 1 (x+d) ≠ 0
  bot : ∀ x, i < x → x < P.length → entry N 2 (x+d) = entry P 2 x
  high : ∀ x, i < x → x < P.length → TRIO.le1 P i x →
    (valuation N).o (x+d) = sh V U ((valuation P).o x) ∧
    (valuation N).v (x+d) = shf V U ((valuation P).v x)
  low : ∀ x, i < x → x < P.length → ¬ TRIO.le1 P i x →
    (valuation N).o (x+d) = (valuation P).o x ∧ (valuation N).v (x+d) = (valuation P).v x

variable {P N R : Mat} {V U W : T}

theorem BranchMap.compose (f : BranchMap P N i d V U) (g : BranchMap N R (i+d) j U W)
    (hp : Good3 P (valuation P)) (v : isOT V = true) (u : isOT U = true) (le : V ≤ U)
    (guard : ∀ x, i < x → x < P.length → (TRIO.le1 P i x ↔ TRIO.le1 N (i+d) (x+d))) :
    BranchMap P R i (d+j) V W := by
  have := f.size
  refine ⟨by rw [g.size,f.size,Nat.add_assoc],?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    intro x hx hl <;> rw [← Nat.add_assoc]
  · rw [g.kids _ (by omega) (by omega),f.kids x hx hl,List.map_map]
    simp only [Function.comp_def,Nat.add_assoc]
  · rw [g.cl _ (by omega) (by omega),f.cl x hx hl,List.map_map]
    simp only [Function.comp_def,Nat.add_assoc]
  · intro k hk eq
    rw [← Nat.add_assoc]
    exact g.bump _ (by omega) (by omega) _ (by rw [f.kids x hx hl];exact List.mem_map_of_mem hk)
      (f.bump x hx hl k hk eq)
  · intro k hk eq
    rw [← Nat.add_assoc]
    exact g.jump _ (by omega) (by omega) _ (by omega) (f.jump x hx hl k hk eq)
  · exact fun pos => g.pos _ (by omega) (by omega) (f.pos x hx hl pos)
  · rw [g.bot _ (by omega) (by omega),f.bot x hx hl]
  · intro h
    obtain ⟨a,b⟩ := f.high x hx hl h
    obtain ⟨a',b'⟩ := g.high _ (by omega) (by omega) ((guard x hx hl).mp h)
    rw [a',b',a,b,join_sh v u le (hp.ot_o _ hl),join_shf v u le (hp.ot_v _ hl)]
    exact ⟨rfl,rfl⟩
  intro h
  obtain ⟨a,b⟩ := f.low x hx hl h
  obtain ⟨a',b'⟩ := g.low _ (by omega) (by omega) (mt (guard x hx hl).mpr h)
  exact ⟨a'.trans a,b'.trans b⟩

theorem Lift.branchMap (f : Lift P N i (i+d) t) (hs : standard P) (hg : Good3 P (valuation P))
    (v : isOT V = true) (base : (valuation P).v i = V)
    (eq : ∀ a, a < t → (valuation P).o (i+a) = (valuation N).o (i+d+a) ∧
      (valuation P).v (i+a) = (valuation N).v (i+d+a)) :
    BranchMap P N i d V V := by
  have := f.left.len
  have := f.right.len
  refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro x hx hl <;>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hx.le <;>
    have ha : a < t := by omega
  · obtain ⟨A,_,l,r⟩ := f.kids ha
    rw [show i+a+d = i+d+a by omega,r,l,List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp_apply];omega
  · obtain ⟨A,len,l,r⟩ := f.kids ha
    rw [show i+a+d = i+d+a by omega,CL,CL,r,l,List.filter_map,List.filter_map,List.map_map]
    congr 1
    · funext z; simp only [Function.comp_apply];omega
    · apply List.filter_congr
      intro z hz
      have h : i+z ∈ children P (i+a) := by rw [l];exact List.mem_map_of_mem hz
      have := (mem_children h).1
      exact decide_eq_decide.mpr (f.contributes ha (len z hz) (by omega)).symm
  · intro k hk h
    obtain ⟨lt,len⟩ := mem_children hk
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ k)
    rw [show i+b+d = i+d+b by omega,show i+a+d = i+d+a by omega]
    exact (f.bump_iff ha (by omega : b < t)).mp h
  · intro k hk h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show i+b+d = i+d+b by omega,show i+a+d = i+d+a by omega]
    exact f.upgrade ha h
  · rw [show i+a+d = i+d+a by omega,f.mid a ha];exact id
  · rw [show i+a+d = i+d+a by omega,f.bot a ha]
  · intro h
    have gt := guard_high hs hg h hx
    rw [base] at gt
    rw [show i+a+d = i+d+a by omega,same_sh v (hg.ot_o _ hl),same_shf v (hg.ot_v _ hl) gt.le]
    exact ⟨(eq a ha).1.symm,(eq a ha).2.symm⟩
  intro _
  rw [show i+a+d = i+d+a by omega]
  exact ⟨(eq a ha).1.symm,(eq a ha).2.symm⟩


#print axioms BranchMap.compose
#print axioms Lift.branchMap
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
