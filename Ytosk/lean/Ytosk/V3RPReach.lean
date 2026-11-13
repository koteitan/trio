import Ytosk.V3RPStep

namespace Ytosk.V3Main.SeedPF
open T Classical WfExQ1 WfExQ2 WfAbsW WfT2X G

/-- `true` denotes an o-call; `false` denotes a v-call. -/
abbrev ColCall := Bool × Nat

/-- The value-free rightmost column walk. -/
inductive ColStep (M : Mat) : ColCall → ColCall → Prop
  | counted {i e : Nat} {L : List Nat} : i < M.length →
      CL M i = L ++ [e] → ColStep M (true, i) (true, e)
  | uncounted {i : Nat} : i < M.length → CL M i = [] →
      ColStep M (true, i) (false, i)
  | upgrade {i k : Nat} : i < M.length → entry M 1 i ≠ 0 → entry M 2 i = 0 →
      upg M i = some k → ColStep M (false, i) (false, k)
  | bump {i j k : Nat} {J R K : List Nat} : i < M.length →
      entry M 1 i ≠ 0 → entry M 2 i ≠ 0 →
      children M i = J ++ j :: R → col M j = bump M i →
      (∀ e ∈ R, col M e ≠ bump M i) → children M j = K ++ [k] →
      ColStep M (false, i) (true, k)

abbrev ColPath (M : Mat) := Relation.ReflTransGen (ColStep M)

/-- A subtree ends at its last column, or at the parent of a final leaf bump. -/
def ColReach (M : Mat) (i x : Nat) : Prop :=
  ColPath M (true, i) (false, x) ∨
    ∃ p, ColPath M (true, i) (false, p) ∧
      x ∈ children M p ∧ col M x = bump M p ∧ children M x = []

/-- The global instance of structural reach needed for the last root. -/
def HColReach : Prop :=
  ∀ M, Std M → M ≠ SRO → M ≠ [] → col M (M.length - 1) ≠ (0, 0, 0) →
    ∀ R, Anc0 M R (M.length - 1) → col M R = (0, 0, 0) →
      ColReach M R (M.length - 1)

end Ytosk.V3Main.SeedPF
