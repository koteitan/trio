import Inverse.VaultReturnLayer

/-! # Comparable values on every shorter nested window -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}


theorem nb_cut (hl : i < t) : TNB (M.take t) i ↔ TNB M i := by
  constructor
  · intro h j hp
    have := par_lt _ _ _ _ hp
    have e := h j (by rw [par_take M 0 _ hl,hp])
    rwa [col_take M hl,bump_take M (by omega)] at e
  intro h j hp
  rw [par_take M 0 _ hl] at hp
  have := par_lt _ _ _ _ hp
  rw [col_take M hl,bump_take M (by omega)]
  exact h _ hp

structure LayerRows (M : Mat) (x y t : Nat) : Prop where
  keys : ∀ c, x ≤ c → c < x+t →
    CL (M.take (y+t)) (c+(y-x)) = (CL (M.take (x+t)) c).map (· + (y-x))
  tree : ∀ c, x ≤ c → c < x+t →
    children (M.take (y+t)) (c+(y-x)) = (children (M.take (x+t)) c).map (· + (y-x))
  bump : ∀ c, x ≤ c → c < x+t → ∀ e ∈ children (M.take (x+t)) c,
    col (M.take (x+t)) e = Ytosk.bump (M.take (x+t)) c →
    col (M.take (y+t)) (e+(y-x)) = Ytosk.bump (M.take (y+t)) (c+(y-x))
  jump : ∀ c, x < c → c < x+t → ∀ e, x ≤ e → upg (M.take (x+t)) c = some e →
    upg (M.take (y+t)) (c+(y-x)) = some (e+(y-x))

structure InnerWindow (M : Mat) (x b y t : Nat) : Prop extends InnerStart M x b y t where
  layer : Layer M x y t
  rows : ∀ q, 1 < q → q ≤ t → LayerRows M x y q
  bound : ∀ q, 1 < q → q ≤ t → ∀ c, x ≤ c → c < x+q → TNB M c →
    (valuation (M.take (x+q))).o c ≤ (valuation (M.take (y+q))).o (c+(y-x)) ∧
    (valuation (M.take (y+q))).o (c+(y-x)) ≤ (valuation (M.take b)).o c ∧
    (valuation (M.take (x+q))).v c ≤ (valuation (M.take (y+q))).v (c+(y-x)) ∧
    (valuation (M.take (y+q))).v (c+(y-x)) ≤ (valuation (M.take b)).v c
  still : ∀ q, 1 < q → q ≤ t → TRIO.le1 M x (x+q-1) →
    ∀ c, x ≤ c → c < x+q → TNB M c →
    (valuation (M.take (y+q))).o (c+(y-x)) = (valuation (M.take (x+q))).o c ∧
    (valuation (M.take (y+q))).v (c+(y-x)) = (valuation (M.take (x+q))).v c

theorem BranchMap.rowsAt {V U : T} (before : x ≤ y) (len : y+t ≤ M.length)
    (old : i < x)
    (map : BranchMap (M.take (x+t)) (M.take (y+t)) i (y-x) V U) :
    LayerRows M x y t := by
  constructor <;> intro c h l
  · exact map.cl c (by omega) (by rw [List.length_take];omega)
  · exact map.kids c (by omega) (by rw [List.length_take];omega)
  · exact map.bump c (by omega) (by rw [List.length_take];omega)
  intro e he
  exact map.jump c (by omega) (by rw [List.length_take];omega) e (by omega)

theorem OuterCopies.between (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (copies : OuterCopies M x b a u)
    (pos : 1 < t) (le : t ≤ u)
    (path : Anc0 M (x+m) c) (hl : c < x+t) (nb : TNB M c) :
    (valuation (M.take (x+t))).o c ≤ (valuation (M.take (a+t))).o (c+(a-x)) ∧
    (valuation (M.take (a+t))).o (c+(a-x)) ≤ (valuation (M.take b)).o c ∧
    (valuation (M.take (x+t))).v c ≤ (valuation (M.take (a+t))).v (c+(a-x)) ∧
    (valuation (M.take (a+t))).v (c+(a-x)) ≤ (valuation (M.take b)).v c := by
  have := f.gap.size
  have := f.before
  have xc := (mem_children f.left).1.trans_le path.le
  have pair := bound c path (by omega) ((nb_cut (by omega)).mpr nb)
  have hi := prior_le hs hv (by omega : c+(a-x) < a+t) (by omega : a+t ≤ a+u) f.gap.size
  have hv' := prior_v_le hs hv (by omega : c+(a-x) < a+t) (by omega : a+t ≤ a+u) f.gap.size
  have map := copies.maps _ pos le
  have cl : c < (M.take (x+t)).length := by rw [List.length_take];omega
  refine ⟨?_,hi.trans pair.1.upper,?_,hv'.trans pair.2.upper⟩ <;>
    by_cases g : TRIO.le1 (M.take (x+t)) x c
  · have good := (hv _ (by omega : x+t < M.length)).1.1
    have ot := good.ot_v _ (xc.trans cl)
    rw [copies.root _ pos le] at ot
    rw [(map.high _ xc cl g).1]
    exact le_sh ot copies.ot f.lt.le (good.ot_o _ cl)
  · exact (map.low _ xc cl g).1.symm.le
  · have good := (hv _ (by omega : x+t < M.length)).1.1
    have ot := good.ot_v _ (xc.trans cl)
    have above := guard_high (Sibling.take hs) good g xc
    rw [copies.root _ pos le] at ot above
    rw [(map.high _ xc cl g).2]
    exact le_shf_self ot copies.ot f.lt.le (good.ot_v _ cl) above.le
  exact (map.low _ xc cl g).2.symm.le

theorem ActivePath.ZeroNode.window (hs : standard M) (hv : Prior M)
    (cnt : CountedSpan M x b i k a r u m l D F)
    (bound : BranchBounds M x b a u m) (copies : OuterCopies M x b a u)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (start : InnerStart M (x+z') b (a+z') (u-z')) :
    InnerWindow M (x+z') b (a+z') (u-z') := by
  have f := cnt.frame
  have := f.before
  have := f.gap.size
  have := cur.old
  have := (mem_children f.left).1
  have := cur.path.le
  have sub (c) (lo : x+z' ≤ c) (hi : c < x+u) : Anc0 M (x+m) c :=
    cur.path.trans (anc_between cur.active _ lo hi.le)
  refine ⟨start,(f.gap.same.layer f.before.le f.gap.size.le).slice (by omega),?_,?_,?_⟩
  · intro q pos le
    have map := copies.maps (z'+q) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc,show a-x = a+z'-(x+z') by omega] at map
    exact map.rowsAt (by omega) (by omega) (by omega)
  · intro q pos le c lo hi nb
    rw [Nat.add_assoc,Nat.add_assoc a,show a+z'-(x+z')=a-x by omega]
    exact copies.between hs hv f bound (by omega) (by omega) (sub _ lo (by omega)) (by omega) nb
  intro q pos le last c lo hi nb
  rw [Nat.add_assoc] at last
  rw [Nat.add_assoc,Nat.add_assoc x,show a+z'-(x+z')=a-x by omega]
  exact cnt.inner_still hs hv bound copies cur (by omega) (by omega) last (sub _ lo (by omega))
    (by omega) ((nb_cut (by omega)).mpr nb)


#print axioms ActivePath.ZeroNode.window
#print axioms OuterCopies.between
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
