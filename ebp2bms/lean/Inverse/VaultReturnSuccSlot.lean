import Inverse.VaultReturnAbovePeer

/-! # A raised bottom-zero child fixes the earlier summands -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

structure SuccSlot (M : Mat) (i c : Nat) (B : List T) : Prop where
  child : c ∈ children M i
  top : entry M 2 c = 0
  up : entry M 1 i < entry M 1 c
  before : (CL (M.take c) i).map (valuation (M.take (c+1))).o = B

theorem SuccSlot.read (hs : standard M) (hv : Prior M) (f : SuccSlot M i c B) :
    ∃ R, kids M i = B ++ (valuation M).o c::R := by
  have cut := cl_snoc hs hv f.child (zero_take f.child f.top (by omega : c < c+1))
  obtain ⟨D,ed,fix,_⟩ := extend hs hv (mem_children f.child).2 cut
  exact ⟨D.map (valuation M).o,by rw [Divergence.kids,ed,List.map_append,List.map_cons,fix,f.before]⟩

theorem SuccSlot.of_cl (hs : standard M) (hv : Prior M) (ch : c ∈ children M i)
    (top : entry M 2 c = 0) (up : entry M 1 i < entry M 1 c)
    {A D : List Nat} (ed : CL M i = A ++ c::D) : SuccSlot M i c (A.map (valuation M).o) := by
  have cut := cl_snoc hs hv ch (zero_take ch top (by omega : c < c+1))
  obtain ⟨F,ef,fix,_⟩ := extend hs hv (mem_children ch).2 cut
  have ord := cl_sorted M i
  rw [ed] at ord
  obtain rfl := split_position (ed.symm.trans ef) ord
  exact ⟨ch,top,up,fix.symm⟩

theorem SuccSlot.copy (hs : standard M) (hv : Prior M) (f : SuccSlot M i (i+q) B)
    (peer : Immediate M i k) (match' : Aligned M i k (q+1)) (len : k+q < M.length) :
    SuccSlot M k (k+q) B := by
  have := (mem_children f.child).1
  have ik := (mem_children peer.child).1
  have hd := (anc0_e0_lt peer.path ik.ne).le
  have a := (plain_match hd).mpr match'
  have ch := a.child_inside hs (by omega) (by omega : q < q+1) (m:=0) f.child
  rw [Nat.add_zero] at ch
  have top := (match' q (by omega)).2.2.symm.trans f.top
  have up := (peer.mid.symm.trans_lt f.up).trans_eq (match' q (by omega)).2.1
  refine ⟨ch,top,up,?_⟩
  have both := plain_rows ik (by omega : 0 < q+1) (by omega) peer.zero peer.bottom match'
    (peer.deep_left ik match') (fun u hu => (peer.synced hs hv (by omega) match' _ le_rfl u hu).1)
  rw [← Nat.add_assoc,← Nat.add_assoc,Divergence.kids,Divergence.kids,
    cl_snoc hs hv f.child (zero_take f.child f.top (by omega)),
    cl_snoc hs hv ch (zero_take ch top (by omega)),List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,f.before] at both
  exact (prefix_slot both (by have h := congrArg List.length both;simp only [List.length_append,List.length_singleton] at h;omega)).1

theorem Immediate.through (hs : standard M) (hv : Prior M)
    (peer : Immediate M i k) (sharp : Broad.Sharp M rk r) (hr : rk true k < r)
    (ch : i+q ∈ children M i) (bot : entry M 2 (i+q) = 0)
    (size : i+q+1 < M.length)
    (le : (valuation (M.take (i+q+1))).o i ≤ (valuation M).o k) :
    Aligned M i k (q+1) ∧ k+q < M.length := by
  obtain ⟨ik,kl⟩ := mem_children peer.child
  have := (mem_children ch).1
  rcases peer.compare hs with full|⟨t,g⟩
  · by_cases long : k+q < M.length
    · exact ⟨fun _ hx => full _ (by omega),long⟩
    have eq := (peer.synced hs hv (by omega) full _ le_rfl 0 (by omega)).1
    rw [Nat.add_zero,Nat.add_zero,show k+(M.length-k) = M.length by omega,List.take_length] at eq
    have H := prior_data hs hv size
    have grow := strict_append H (hv _ size).1.1 (x:=i) (by omega)
      (by rw [List.take_take,min_eq_left (by omega)];exact cl_snoc hs hv ch (zero_take ch bot (by omega)))
    rw [List.take_take,min_eq_left (by omega)] at grow
    exact (le.not_gt (eq.symm.trans_lt ((prior_le hs hv (by omega) (by omega) (by omega)).trans_lt grow))).elim
  have := g.size
  have := g.pos
  by_cases long : q < t
  · exact ⟨fun _ hx => g.same _ (by omega),by omega⟩
  have win : Broad.Chain M i k t := ⟨g,hs,.direct peer g,peer.synced hs hv g.size.le g.same⟩
  have gt := sharp (s:=0) win g.pos hr peer.bottom (anc_between (anc0_of_child ch) _ (by omega) (by omega))
  exact (le.not_gt (gt.trans_le (prior_le hs hv (by omega) (by omega) size))).elim


#print axioms SuccSlot.copy
#print axioms Immediate.through
#print axioms SuccSlot.read
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
