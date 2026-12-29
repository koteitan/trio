import Inverse.VaultReturnDirectGuard

/-! # Insert a bare term at the next slot of the right row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {V U W X Y E : T} {B L R : List T}

theorem bare_le (s : Single E) (le : U ≤ lev E) : Om U ≤ E := by
  obtain ⟨_,x,y,rfl⟩ := s
  rw [lev_psi] at le
  rcases le.lt_or_eq with lt|rfl
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  exact psi_le_psi_arg (z_le _)

theorem bare_row (right : Row (B ++ Y::R)) (ot : isOT U = true) (low : U ≤ lev Y) :
    Row ((B ++ [Y]) ++ [Om U]) := by
  have le := bare_le (right.1 Y (by simp)) low
  obtain ⟨first,_,all⟩ := List.pairwise_append.mp right.2
  rw [List.append_assoc,List.singleton_append]
  constructor
  · intro e he
    rcases List.mem_append.mp he with mem|mem
    · exact right.1 _ (List.mem_append_left _ mem)
    rcases List.mem_cons.mp mem with rfl|mem
    · exact right.1 _ (by simp)
    rw [List.mem_singleton.mp mem]
    exact ⟨isOT_psi_zz ot,_,_,rfl⟩
  apply List.pairwise_append.mpr
  refine ⟨first,by simp [le],?_⟩
  intro e he q hq
  have up := all e he Y List.mem_cons_self
  rcases List.mem_cons.mp hq with rfl|h
  · exact up
  rw [List.mem_singleton.mp h]
  exact le.trans up

theorem bare_order (left : Row (B ++ X::E::L)) (right : Row (B ++ Y::R))
    (le : Y ≤ X) (same : lev Y = lev X ∨ Y = Om (lev Y))
    (ot : isOT U = true) (low : U ≤ lev Y) (small : U ≤ lev E) :
    spArg V z (sumN ((B ++ [Y]) ++ [Om U])) ≤ spArg V z (sumN (B ++ X::E::L)) := by
  apply ordered_le left (bare_row right ot low)
  have y := bare_le (right.1 Y (by simp)) low
  have e := bare_le (left.1 E (by simp)) small
  rcases le.lt_or_eq with lt|rfl
  · obtain ⟨_,w,t,rfl⟩ := left.1 X (by simp)
    right
    refine ⟨B,E::L,[Y,Om U],w,t,rfl,by simp,?_⟩
    intro s b h
    rcases List.mem_cons.mp h with rfl|h
    · refine ⟨lt,?_⟩
      rw [lev_psi,lev_psi] at same
      intro pos _ less
      rcases same with eq|eq
      · exact (less.ne eq).elim
      exact ((z_le _).not_gt (pos.trans_eq (psi.inj eq).2.1)).elim
    have eq := List.mem_singleton.mp h
    exact ⟨eq.trans_le y |>.trans_lt lt,fun pos =>
      ((z_le _).not_gt (pos.trans_eq (psi.inj eq).2.1)).elim⟩
  rcases e.lt_or_eq with lt|eq
  · obtain ⟨_,w,t,rfl⟩ := left.1 E (by simp)
    right
    refine ⟨B ++ [_],L,[Om U],w,t,by simp,rfl,?_⟩
    intro s b h
    have eq := List.mem_singleton.mp h
    exact ⟨eq.trans_lt lt,fun pos => ((z_le _).not_gt (pos.trans_eq (psi.inj eq).2.1)).elim⟩
  exact .inl ⟨L,by simp [eq]⟩



theorem bare_floor (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r) (lower : Broad.BelowRank M rk r) (sharp : Broad.Sharp M rk r)
    (small : r < rk true n) (hi : i < M.length) (zero : entry M 2 i = 0) (hr : rk true i ≤ r)
    (left : Row (B ++ X::E::L)) (eq : kids M i = B ++ Y::R)
    (le : Y ≤ X) (same : lev Y = lev X ∨ Y = Om (lev Y))
    (ot : isOT U = true) (low : U ≤ lev Y) (level : U ≤ lev E)
    (bound : U ≤ succ ((valuation M).v i))
    (hit : spArg ((valuation M).v i) z (sumN (B ++ X::E::L)) ≤ argAt M i) :
    ∃ e S, R = e::S ∧ U ≤ lev e := by
  have right := earlier_row h hh hi (hr.trans_lt small)
  rw [eq] at right
  have no := successor_order H hv h hh prior lower sharp small hi zero hr (bare_row right ot low)
    (by rw [Om,lev_psi];exact bound) (R:=R) (by rw [eq,List.append_assoc,List.singleton_append])
    ((bare_order left right le same ot low level).trans hit)
  cases R with
  | nil => exact (no (.inl ⟨_,_,rfl⟩)).elim
  | cons e R => exact ⟨e,R,rfl,lev_le_of_le (head_le no)⟩

#print axioms bare_floor
#print axioms bare_order
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
