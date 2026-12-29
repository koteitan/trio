import Inverse.VaultReturnLowerLink

/-! # Matched descent through two consecutive bottom-one entries -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

structure LowerChoice (M : Mat) (x b i a u z' e : Nat) : Prop where
  late : z' < e
  old : e < u
  left : LowerLink M (x+z') (x+e)
  right : LowerLink M (a+z') (a+e)
  source : LowerLink M (i+z') (i+e)
  bot : entry M 2 (x+e) = 0
  rev : (valuation (M.take b)).o (x+e) ≤ (valuation M).o (a+e)
  motion : Anc0 M (x+e) (x+u) ∨ (valuation (M.take b)).o (x+e) < (valuation M).o (a+e)
  suffix : (valuation (M.take (a+u))).o (a+e) < (valuation M).o (a+e) →
    ∀ j, a+e ≤ j → j < a+u → Anc0 M (a+e) j

theorem BumpChoice.link (hs : standard M) (g : HeartMatch M x j r u)
    (size : j+u ≤ M.length) (xl : x+u < M.length)
    (cur : ZeroAbove M x (x+z')) (ch : x+q ∈ children M (x+z'))
    (high : entry M 1 (x+q) = entry M 1 (x+z')+1)
    (path : Anc0 M (x+q) (x+u)) (f : BumpChoice M x b a u q y e) :
    LowerLink M (j+z') (j+e) := by
  have := f.old
  have := (mem_children f.under.1).1
  have := (mem_children f.child).1
  have := (mem_children ch).1
  obtain ⟨hc,eq⟩ := f.under
  have he := f.child
  rw [children_take,List.mem_filter] at hc he
  rw [col_take M (by omega),bump_take M (by omega)] at eq
  have := bump_e1 eq
  have := cur.high
  have := f.lower hs path xl
  have hq := g.child_inside hs size (by omega) ch
  have hy := g.child_inside hs size (by omega) hc.1
  have hk := g.child_inside hs size (by omega) he.1
  have gz := cur.guard
  have gq := guard_child ch gz (by omega)
  have gy := guard_child hc.1 gq (by omega)
  have mz := g.middle (by omega : z' < u)
  have mq := g.middle (by omega : q < u)
  have my := g.middle (by omega : y < u)
  have me := g.middle f.old
  rw [if_pos gz] at mz
  rw [if_pos gq] at mq
  rw [if_pos gy] at my
  split at me <;> exact .previous hq (.previous hy (.single hk (by omega)) (by omega)) (by omega)

theorem BumpChoice.lower_choice (hs : standard M) (hv : Prior M)
    (g : StableFrame M x b a r u m) (start : HeartMatch M x i t u) (il : i+u ≤ M.length)
    (cur : AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    (f : BumpChoice M x b a u q y e) : LowerChoice M x b i a u z' e := by
  have := f.old
  have := (mem_children f.under.1).1
  have := (mem_children f.child).1
  have := (mem_children pt.child).1
  have := g.len
  have := g.size
  have := g.gap.size
  obtain ⟨hc,eq⟩ := f.under
  have he := f.child
  rw [children_take,List.mem_filter] at hc he
  rw [col_take M (by omega),bump_take M (by omega)] at eq
  have := bump_e1 eq
  have := f.lower hs pt.path (by omega)
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have left : LowerLink M (x+z') (x+e) :=
    .previous pt.child (.previous hc.1 (.single he.1 (by omega)) (by omega)) (by omega)
  refine ⟨by omega,f.old,left,f.link hs g.gap.same g.gap.size.le (by omega) cur.left pt.child mid pt.path,
    f.link hs start il (by omega) cur.left pt.child mid pt.path,
    grand_zero hs hc.1 eq he.1,f.rev,f.motion,?_⟩
  intro inc j lo hi
  have parent := (g.gap.same.ancestor (by omega) (by omega : q ≤ j-a)
    (g.gap.same.depth (by omega : j-a < u))).mp
    (anc_between pt.path (x+(j-a)) (by omega) (by omega))
  rw [show a+(j-a)=j by omega] at parent
  have ch : a+y ∈ children (M.take (a+u)) (a+q) := by
    rw [children_take,List.mem_filter]
    exact ⟨g.gap.same.child_inside hs g.gap.size.le (by omega) hc.1,decide_eq_true (by omega)⟩
  have child : a+e ∈ children (M.take (a+u)) (a+y) := by
    rw [children_take,List.mem_filter]
    exact ⟨g.gap.same.child_inside hs g.gap.size.le (by omega) he.1,decide_eq_true (by omega)⟩
  have tq := (e2_of_col (g.gap.same _ pt.old)).trans top
  have ty : entry M 2 (a+y) = 1 :=
    (e2_of_col (g.gap.same _ (by omega : y < u))).trans (e2_of_col eq)
  obtain ⟨A,ea⟩ := grew_last hs hv g.gap.size.le (by rw [entry_take M 2 (by omega),tq];decide)
    ch (anc0_of_child child) (by omega) inc
  obtain ⟨B,eb⟩ := grew_last hs hv g.gap.size.le (by rw [entry_take M 2 (by omega),ty];decide)
    child (.refl _) (by omega) inc
  have size : j < (M.take (a+u)).length := by rw [List.length_take];omega
  have h := anc0_last_child (show (children (M.take (a+u)) (a+q)).getLast? = some (a+y) by simp [ea])
    (anc0_to_take parent hi) (by omega) size
  exact anc0_of_take (anc0_last_child (by simp [eb]) h lo size)


#print axioms BumpChoice.lower_choice
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
