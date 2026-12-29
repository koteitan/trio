import Inverse.VaultReturnPastRank

/-! # The branch comparison only needs a following sibling at the cut -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Broad
structure BranchExit (M : Mat) (i d c : Nat) : Prop where
  child : d ∈ children M i
  path : Anc0 M d c
  next : c+1 ∈ children M i

theorem BranchExit.bounded (f : BranchExit M i d c) (_hl : c+1 < M.length)
    (path : Anc0 M d k) : k ≤ c := by
  by_contra! lt
  have := f.path.le
  exact not_anc_sib f.child f.next (by omega) (anc_between path _ (by omega) lt)

structure BranchBound (N M : Mat) (x i c d : Nat) : Prop where
  left : standard N
  valid : Prior N
  good : Good3 N (valuation N)
  right : standard M
  prior : Prior M
  exit : BranchExit N x i c
  room : c+1 < N.length
  len : c+1+d < M.length
  link : BranchMap (N.take (c+1)) (M.take (c+1+d)) x d ((valuation N).v x) ((valuation M).v (x+d))
  equal : (valuation (N.take (c+1))).v x = (valuation N).v x
  mono : (valuation N).v x ≤ (valuation M).v (x+d)
  low : (valuation N).v c ≤ (valuation M).v (c+d)
  still : ∀ j, Anc0 N i j → TNB N j →
    ((valuation (N.take (c+1))).o j = (valuation N).o j →
      (valuation (M.take (c+1+d))).o (j+d) = (valuation N).o j) ∧
    ((valuation (N.take (c+1))).v j = (valuation N).v j →
      (valuation (M.take (c+1+d))).v (j+d) = (valuation N).v j)
  rise : ∀ j k, Anc0 N i j → j < k → k ≤ c → par N 0 k = some j → entry N 1 j < entry N 1 k →
    entry M 1 (j+d) < entry M 1 (k+d)


end Broad

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| Transport.recheck [``BranchBound.compare]



theorem BranchBounds.still (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (root : (valuation (M.take (x+u))).v x = (valuation (M.take b)).v x)
    (link : BranchMap (M.take (x+u)) (M.take (i+u)) x d
      ((valuation (M.take b)).v x) ((valuation M).v i))
    (oi : isOT ((valuation M).v i) = true) (oa : isOT ((valuation M).v a) = true)
    (le : (valuation (M.take b)).v x ≤ (valuation M).v i)
    (lt : (valuation M).v i < (valuation M).v a)
    (path : Anc0 M (x+m) j) (old : j < x+u) (nb : TNB (M.take (x+u)) j) :
    ((valuation (M.take (x+u))).o j = (valuation (M.take b)).o j →
      (valuation (M.take (i+u))).o (j+d) = (valuation (M.take b)).o j) ∧
    ((valuation (M.take (x+u))).v j = (valuation (M.take b)).v j →
      (valuation (M.take (i+u))).v (j+d) = (valuation (M.take b)).v j) := by
  have := f.len
  have := f.size
  have jl : j < (M.take (x+u)).length := by rw [List.length_take];omega
  have xj := (mem_children f.left).1.trans_le path.le
  by_cases gd : TRIO.le1 (M.take (x+u)) x j
  case neg =>
    obtain ⟨o,v⟩ := link.low _ xj jl gd
    exact ⟨fun e => o.trans e,fun e => v.trans e⟩
  obtain ⟨o,v⟩ := link.high _ xj jl gd
  obtain ⟨o',v'⟩ := f.link.high _ xj jl gd
  obtain ⟨ob,vb⟩ := bound _ path old nb
  have good := (hv _ (by omega : x+u < M.length)).1.1
  have hi := guard_high (Sibling.take hs) good gd xj
  have ox := good.ot_v _ (xj.trans jl)
  rw [root] at ox hi
  have ot := good.ot_o _ jl
  have vt := good.ot_v _ jl
  rw [o,v]
  rcases le.eq_or_lt with eq|gap
  · rw [← eq,same_sh ox ot,same_shf ox vt hi.le]
    exact ⟨id,id⟩
  constructor
  · intro e
    apply le_antisymm _ (e.ge.trans (le_sh ox oi le ot))
    apply le_trans (le_sh oi oa lt.le (isOT_sh ox oi gap ot))
    rw [join_sh ox oi le ot,← o']
    exact ob.upper
  intro e
  apply le_antisymm _ (e.ge.trans (le_shf_self ox oi le vt hi.le))
  apply le_trans (le_shf_self oi oa lt.le (isOT_shf ox oi gap vt) (le_shf ox oi le vt hi.le))
  rw [join_shf ox oi le vt,← v']
  exact vb.upper

#print axioms BranchBounds.still
#print axioms Broad.BranchBound.compare
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
