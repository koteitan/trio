import Inverse.VaultReturnMirror

/-! # Transport children, middle parents and upgrades through a truncated copy -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure CopyLinks (P N : Mat) (i d : Nat) : Prop where
  tree : ∀ x, i ≤ x → x < P.length → Anc0 P i x
  kids : ∀ x, i ≤ x → x < P.length → children N (x+d) = (children P x).map (· + d)
  mid : ∀ x, i < x → x < P.length → par N 1 (x+d) = (par P 1 x).map (sft i d)
  jump : ∀ x, i < x → x < P.length → upg N (x+d) = (upg P x).map (sft i d)

theorem Mirror.links (f : Mirror M i d r q n) (ht : t ≤ (n-1)*d) :
    CopyLinks ((TRIO.gexp M i d q r (n-1)).take (i+t))
      ((TRIO.gexp M i d q r n).take (i+d+t)) i d := by
  let N := TRIO.gexp M i d q r n
  let P := TRIO.gexp M i d q r (n-1)
  have hN : N.length = i+n*d := TRIO.gexp_length f.len
  have hP : P.length = i+(n-1)*d := TRIO.gexp_length f.len
  have hn := f.count
  have eq : n*d = (n-1)*d+d := by rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have hlen : (P.take (i+t)).length = i+t := by rw [List.length_take];omega
  constructor <;> intro x hx hl <;> rw [hlen] at hl <;>
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ x)
  · apply (anc0_congr_le (B:=i+u) (fun _ _ => par_take P 0 _ (by omega : _ < i+t)) le_rfl).mpr
    exact ancP_r f.len f.width f.path f.depth f.count f.deeper f.rise f.guard (by omega)
  · rw [children_take,children_take,show i+u+d = i+d+u by omega,
      children_shift2 f.len f.width f.path f.depth f.count (by omega : u < (n-1)*d),List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    exact decide_eq_decide.mpr (by dsimp;omega)
  · rw [par_take N 1 _ (by omega),par_take P 1 _ (by omega),show i+u+d = i+d+u by omega]
    exact par1_copy2 f.len f.width f.path f.depth f.count f.deeper f.rise f.guard (by omega) (by omega)
  by_cases last : u+1 = t
  · rw [show i+u+d = i+d+t-1 by omega,show i+u = i+t-1 by omega,
      upg_take_last N (by omega) (by omega),upg_take_last P (by omega) (by omega),Option.map_none]
  rw [upg_take N (by omega),upg_take P (by omega),show i+u+d = i+d+u by omega]
  exact upg_copy2 f.len f.width f.path f.depth f.count f.deeper f.rise f.guard f.zero (by omega) (by omega)

theorem Heart.links (h : Heart M i (i+d) r) (pos : 0 < r)
    (match' : HeartMatch M i (i+d) r t) (hl : i+d+t ≤ M.length) :
    CopyLinks (M.take (i+t)) (M.take (i+d+t)) i d := by
  let n := t+2
  have hn : 2 ≤ n := by unfold n;omega
  have f := h.mirror pos hn
  have ht : t ≤ (n-1)*d :=
    (show t ≤ n-1 by unfold n;omega).trans (Nat.le_mul_of_pos_right _ f.width)
  have eq := f.prefix_eq (by rw [List.take_take,min_eq_left (by omega)]) rfl match' hl ht
  have links := f.links ht
  have old := congrArg (List.take (i+t)) eq
  simp only [List.take_take,min_eq_left (by omega : i+t ≤ i+d+t)] at old
  rw [← ASib.gexp_take_prev f.len f.width (by omega : 1 ≤ n),List.take_take,
    min_eq_left (by omega : i+t ≤ i+(n-1)*d),old,eq] at links
  exact links


#print axioms Heart.links
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
