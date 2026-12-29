import Inverse.VaultReturnCopyFrame

/-! # Transport the filter for counted children through a raised return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem above_source {P : Mat} (hx : Anc0 P i c) (hc : i < c) (h : upg P x = some c) : i < x := by
  have e := upg_le h
  by_contra! le
  have ex : x = i := by omega
  subst x
  have := upg_lt_of_child (anc_between hx (i+1) (by omega) (by omega)) h
  omega

namespace CopyFrame
variable {P N : Mat} (f : CopyFrame P N i d r)
include f

theorem used (hx : i ≤ x) (hl : x < P.length) (hc : c ∈ children P x) :
    isUpg N (c+d) = isUpg P c := by
  have hxc := (mem_children hc).1
  have path := (f.tree x hx hl).trans (anc0_of_child hc)
  have size := f.size
  have path' : Anc0 N (i+d) (c+d) := by
    have ic := hx.trans_lt hxc
    clear hc hxc
    induction path with
    | refl => omega
    | @step y z hp ha ih =>
      have lt := par_lt _ _ _ _ hp
      have : y < P.length := lt.trans (anc0_lt_len (Anc0.step hp ha) ic.ne)
      have mem : z ∈ children P y := mem_children_iff.mpr ⟨anc0_lt_len (Anc0.step hp ha) ic.ne,hp⟩
      have lifted : z+d ∈ children N (y+d) := by
        rw [f.kids _ ha.le this];exact List.mem_map_of_mem mem
      apply Anc0.step (mem_children_iff.mp lifted).2
      rcases ha.le.lt_or_eq with lt'|eq
      · exact ih lt'
      rw [eq];exact .refl _
  apply Bool.eq_iff_iff.mpr
  simp only [isUpg,List.any_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨m,hm,hu⟩
    have h := above_source path' (by omega) hu
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ m)
    rw [Nat.add_comm d v] at hu
    rw [f.jump v (by omega) (by omega)] at hu
    obtain ⟨w,he,hw⟩ := Option.map_eq_some_iff.mp hu
    unfold sft at hw
    split at hw <;> [skip;omega]
    obtain rfl : w = c := by omega
    exact ⟨v,by omega,he⟩
  rintro ⟨m,hm,hu⟩
  have h := above_source path (by omega) hu
  refine ⟨m+d,by omega,?_⟩
  rw [f.jump _ h hm,hu,Option.map_some,sft,if_pos (by omega)]

theorem top (hx : i ≤ x) (hl : x < P.length) : topped N (x+d) = topped P x := by
  unfold topped
  rw [f.kids x hx hl,List.getLast?_map]
  cases he : (children P x).getLast? with
  | none => rfl
  | some k => simp only [Option.map_some,f.bump_eq x k hx hl (List.mem_of_getLast? he)]

theorem counted (x c) (hx : i ≤ x) (hl : x < P.length) (hc : c ∈ children P x) :
    Counted N (x+d) (c+d) ↔ Counted P x c := by
  unfold Counted
  rw [f.top (hx.trans (mem_children hc).1.le) (mem_children hc).2,
    f.used hx hl hc]
  exact and_congr (not_congr (f.bump_eq x c hx hl hc)) Iff.rfl

theorem cl (hx : i ≤ x) (hl : x < P.length) : CL N (x+d) = (CL P x).map (· + d) := by
  unfold CL
  rw [f.kids _ hx hl,List.filter_map]
  congr 1
  apply List.filter_congr
  intro c hc
  exact decide_eq_decide.mpr (f.counted x c hx hl hc)

end CopyFrame


#print axioms CopyFrame.cl
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
