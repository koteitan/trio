import Inverse.VaultReturnZeroInduction

/-! # Following an immediate copy through a counted child of bottom row zero -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

structure LowAnchor (M : Mat) (i c : Nat) (B : List T) : Prop where
  child : c ∈ children M i
  top : entry M 2 c = 0
  before : (CL (M.take c) i).map (valuation (M.take (c+1))).o = B

theorem LowAnchor.read (hs : standard M) (hv : Prior M) (f : LowAnchor M i c B) :
    ∃ R, kids M i = B ++ (valuation M).o c::R := by
  have cut := cl_snoc hs hv f.child (zero_take f.child f.top (by omega : c < c+1))
  obtain ⟨D,ed,fix,_⟩ := extend hs hv (mem_children f.child).2 cut
  exact ⟨D.map (valuation M).o,by rw [Divergence.kids,ed,List.map_append,List.map_cons,fix,f.before]⟩

theorem LowAnchor.of_cl (hs : standard M) (hv : Prior M) (ch : c ∈ children M i)
    (top : entry M 2 c = 0)
    {A D : List Nat} (ed : CL M i = A ++ c::D) : LowAnchor M i c (A.map (valuation M).o) := by
  have cut := cl_snoc hs hv ch (zero_take ch top (by omega : c < c+1))
  obtain ⟨F,ef,fix,_⟩ := extend hs hv (mem_children ch).2 cut
  have ord := cl_sorted M i
  rw [ed] at ord
  obtain rfl := split_position (ed.symm.trans ef) ord
  exact ⟨ch,top,fix.symm⟩

theorem LowAnchor.copy (hs : standard M) (hv : Prior M) (f : LowAnchor M i (i+q) B)
    (peer : Immediate M i k) (match' : Aligned M i k (q+1)) (len : k+q < M.length) :
    LowAnchor M k (k+q) B := by
  have := (mem_children f.child).1
  have ik := (mem_children peer.child).1
  have hd := (anc0_e0_lt peer.path ik.ne).le
  have a := (plain_match hd).mpr match'
  have ch := a.child_inside hs (by omega) (by omega : q < q+1) (m:=0) f.child
  rw [Nat.add_zero] at ch
  have top := (match' q (by omega)).2.2.symm.trans f.top
  refine ⟨ch,top,?_⟩
  have both := plain_rows ik (by omega : 0 < q+1) (by omega) peer.zero peer.bottom match'
    (peer.deep_left ik match') (fun u hu => (peer.synced hs hv (by omega) match' _ le_rfl u hu).1)
  rw [← Nat.add_assoc,← Nat.add_assoc,Divergence.kids,Divergence.kids,
    cl_snoc hs hv f.child (zero_take f.child f.top (by omega)),
    cl_snoc hs hv ch (zero_take ch top (by omega)),List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,f.before] at both
  exact (prefix_slot both (by have h := congrArg List.length both;simp only [List.length_append,List.length_singleton] at h;omega)).1

theorem LowAnchor.floor (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (small : rk true i < rk true n) (f : LowAnchor M i c B) (size : c+1 < M.length)
    (row : Row (B ++ L)) (win : Outrun L ((valuation M).o c::R)) :
    (valuation (M.take (c+1))).o i ≤
      psi ((valuation M).v i) (spArg ((valuation M).v i) z (sumN (B ++ L))) z := by
  obtain ⟨x,S,rfl,ge⟩ := win.leading
  have cut := cl_snoc H.std hv f.child (zero_take f.child f.top (by omega : c < c+1))
  have st := Sibling.take (i:=c+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ size).1.1
  have := (mem_children f.child).1
  have := H.len
  have ll : i < (M.take (c+1)).length := by rw [List.length_take];omega
  have mono := (prior_v_le H.std hv (by omega : i < c+1) (by omega : c+1 ≤ p) (by omega)).trans
    ((grow H h hh (by omega : i < p)).2 ((h.rank _ (by omega)).1.trans small))
  rcases mono.lt_or_eq with lt|ref
  · rw [o_cl_eq cons good ll];exact psi_lt_psi_z_iff.mpr (.inl lt) |>.le
  have mem : c ∈ CL M i := List.mem_filter.mpr ⟨f.child,decide_eq_true (counted_zero f.top)⟩
  have le := (prior_le H.std hv (by omega : c < c+1) (by omega : c+1 ≤ p) (by omega)).trans
    (((grow H h hh (by omega : c < p)).1 ((rank_at_child h mem).trans small)).trans ge)
  have hr := cl_vals cons good ll
  rw [o_cl_eq cons good ll,ref,cut,List.map_append,List.map_singleton,f.before]
  rw [cut,List.map_append,List.map_singleton,f.before] at hr
  apply psi_le_psi_arg
  apply ordered_le row hr
  rcases le.lt_or_eq with lt|eq
  · obtain ⟨_,w,t,rfl⟩ := row.1 x (by simp)
    right
    refine ⟨B,S,[_],w,t,rfl,rfl,?_⟩
    intro a b hm
    have e := List.mem_singleton.mp hm
    refine ⟨e.trans_lt lt,?_⟩
    have nil : CL (M.take (c+1)) c = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨l,u⟩ := mem_children (cl_mem_children hk)
      rw [List.length_take] at u
      omega
    rw [o_cl_eq cons good (by rw [List.length_take];omega : c < (M.take (c+1)).length),nil] at e
    have eq : b = z := (psi.inj e).2.1
    exact fun gt => ((z_le _).not_gt (gt.trans_eq eq)).elim
  exact .inl ⟨S,by simp [eq]⟩

theorem LowAnchor.advance (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (small : rk true i < rk true n) (f : LowAnchor M i c B)
    (row : Row (B ++ L)) (win : Outrun L ((valuation M).o c::R))
    (peer : Immediate M i k) (sharp : Broad.Sharp M rk r) (hr : rk true k < r)
    (eq : (valuation M).v i = (valuation M).v k)
    (size : c+1 < M.length)
    (hit : spArg ((valuation M).v i) z (sumN (B ++ L)) ≤ argAt M k) :
    ∃ d, LowAnchor M k d B := by
  obtain ⟨ik,kl⟩ := mem_children peer.child
  have le := f.floor H hv h hh small size row win
  have mem : k ∈ CL M i := List.mem_filter.mpr ⟨peer.child,decide_eq_true (counted_zero peer.bottom)⟩
  have out := (output h hh kl ((rank_at_child h mem).trans small)).1
  have lower : (valuation (M.take (c+1))).o i ≤ (valuation M).o k := by
    rw [out,← eq]
    exact le.trans (psi_le_psi_arg (by rw [eq];rw [eq] at hit;exact hit))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (mem_children f.child).1.le
  obtain ⟨aligned,len⟩ := peer.through H.std hv sharp hr f.child f.top size lower
  exact ⟨_,f.copy H.std hv peer aligned len⟩


#print axioms LowAnchor.advance
#print axioms LowAnchor.of_cl
#print axioms LowAnchor.read
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
