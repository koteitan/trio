import Inverse.VaultReturnSuccSlot

/-! # A return reaching a winning row must also contain the successor slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B P L R : List T} {e w y : T}

theorem Outrun.leading (win : Outrun L (e::R)) :
    ∃ x S, L = x::S ∧ e ≤ x := by
  rcases win with ⟨_,_,rfl⟩|⟨A,D,F,x,y,rfl,er,lt⟩
  · exact ⟨_,_,rfl,le_rfl⟩
  cases A with
  | nil => exact ⟨_,_,rfl,(List.cons.inj er).1.trans_le lt.le⟩
  | cons z' A => exact ⟨_,_,rfl,(List.cons.inj er).1.le⟩

theorem SuccSlot.floor (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (small : rk true i < rk true n) (f : SuccSlot M i c B) (size : c+1 < M.length)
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
  have ref := read_prefix H.std hv (by omega : c < c+1) (mem_children f.child).1 size.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp f.child).2 f.up))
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

theorem SuccSlot.advance (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (small : rk true i < rk true n) (f : SuccSlot M i c B)
    (row : Row (B ++ L)) (win : Outrun L ((valuation M).o c::R))
    (peer : Immediate M i k) (sharp : Broad.Sharp M rk r) (hr : rk true k < r)
    (eq : (valuation M).v i = (valuation M).v k)
    (hit : spArg ((valuation M).v i) z (sumN (B ++ L)) ≤ argAt M k) :
    ∃ d, SuccSlot M k d B := by
  obtain ⟨ik,kl⟩ := mem_children peer.child
  have ck : c < k := by
    by_contra! le
    exact f.up.not_ge ((child_mid H.std peer.child f.child le).trans_eq peer.mid.symm)
  have size : c+1 < M.length := by omega
  have le := f.floor H hv h hh small size row win
  have mem : k ∈ CL M i := List.mem_filter.mpr ⟨peer.child,decide_eq_true (counted_zero peer.bottom)⟩
  have out := (output h hh kl ((rank_at_child h mem).trans small)).1
  have lower : (valuation (M.take (c+1))).o i ≤ (valuation M).o k := by
    rw [out,← eq]
    exact le.trans (psi_le_psi_arg (by rw [eq];rw [eq] at hit;exact hit))
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (mem_children f.child).1.le
  obtain ⟨aligned,len⟩ := peer.through H.std hv sharp hr f.child f.top size lower
  exact ⟨_,f.copy H.std hv peer aligned len⟩


#print axioms SuccSlot.floor
#print axioms SuccSlot.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
