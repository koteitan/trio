import Inverse.VaultReturnThinBridge

/-! # The last child carries the comparison for thin rows -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


structure ThinFrame (M : Mat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  pos : 0 < m
  left : Thin M (x+m)
  right : Thin M (a+m)
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  lt : (valuation (M.take b)).v x < (valuation M).v a
  seen : CL (M.take (x+u)) (x+m) ≠ []
  first : ¬ Outrun (kids (M.take (a+u)) (a+m)) (kids (M.take b) (x+m))
  second : ¬ Outrun (kids (M.take b) (x+m)) (kids M (a+m))

variable {l : Nat}

set_option maxHeartbeats 800000 in
theorem ThinFrame.tail (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n) (sm : rk true (a+m) < rk true n)
    (f : ThinFrame M x b a r u m)
    (hh : Earlier M (valuation M) rk n)
    (eqv : (valuation M).v (a+m) = (valuation (M.take b)).v (x+m)) :
    ∃ l D F, LevelTail M x b a u m l D F ∧
      (D = [] → F = [] → (valuation (M.take b)).o (x+l) = (valuation M).o (a+l) →
        (valuation (M.take b)).o (x+m) = (valuation M).o (a+m)) := by
  have := f.inside
  have := f.before
  have := f.len
  have := f.size
  have al := f.gap.size
  have xm : x < x+m := by have := f.pos;omega
  obtain ⟨A,c,eq⟩ := (nil_or_snoc _).resolve_left f.seen
  have sizes (i) (hi : i ∈ CL (M.take (x+u)) (x+m)) : x+m < i ∧ i < x+u := by
    obtain ⟨lt,le⟩ := mem_children (cl_mem_children hi)
    rw [List.length_take] at le
    omega
  have := sizes c (by simp [eq])
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  have map := f.link.cl _ xm (by rw [List.length_take];omega)
  rw [eq,List.map_append,List.map_singleton,show x+m+(a-x) = a+m by omega,
    show x+l+(a-x) = a+l by omega] at map
  obtain ⟨D,ed,sd,_⟩ := extend (Sibling.take (i:=b) H.std) (prior_part hv b)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,eq] : CL ((M.take b).take (x+u)) (x+m) = A ++ [x+l])
  rw [List.take_take,min_eq_left f.len.le] at sd
  obtain ⟨F,ef,sf',root⟩ := extend H.std hv al.le map
  have first := f.first
  have second := f.second
  rw [Divergence.kids,Divergence.kids,map,ed,List.map_append,List.map_append,
    List.map_singleton,List.map_cons,sd,List.map_map] at first
  have va := h.sub _ (by omega : a < M.length) ((h.rank _ (by omega)).1.trans hr)
  have vx := (hv _ f.size).1.1.ot_v _ (by rw [List.length_take];omega : x < (M.take b).length)
  have same := map_cancel (le:=first) (by
    intro j hj
    obtain ⟨lt,le⟩ := sizes j (by rw [eq];exact List.mem_append_left _ hj)
    have hl : j < (M.take (x+u)).length := by rw [List.length_take];omega
    simp only [Function.comp_apply]
    by_cases g : TRIO.le1 (M.take (x+u)) x j
    · rw [(f.link.high _ (by omega) hl g).1]
      exact le_sh vx va f.lt.le ((hv _ (by omega : x+u < M.length)).1.1.ot_o _ hl)
    exact (f.link.low _ (by omega) hl g).1.ge)
  rw [same] at first
  rw [Divergence.kids,Divergence.kids,ed,ef,List.map_append,List.map_append,
    List.map_cons,List.map_cons,sd,sf',List.map_map,same] at second
  have sub := Outrun.cancel second
  refine ⟨l,D,F,⟨⟨A,eq,map,ed,ef⟩,head_le (Outrun.cancel first),head_le sub,?_,?_⟩,?_⟩
  · intro e win
    rw [e] at sub
    exact sub (win.cons _)
  · intro gain e nil
    have st := Sibling.take (i:=a+u) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];omega :
      a+m < (M.take (a+u)).length),(output h hh (by omega) sm).1,root,t2B,
      map,ef,nil,List.map_append,List.map_append,sf',List.map_singleton,List.map_singleton,e] at gain
    exact (lt_irrefl _ gain)
  intro hd hf tie
  subst D F
  have st := Sibling.take (i:=b) H.std
  rw [(output h hh (by omega) sm).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+m < (M.take b).length),eqv,t2B,ef,ed,List.map_append,List.map_append,sf',sd,
    List.map_map,same,List.map_singleton,List.map_singleton,tie]

theorem thin_frame {r' : Nat} (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prior : Before M p rk r') (lower : Broad.BelowRank M rk r') (sharp : Broad.Sharp M rk r')
    (small : r' < rk true n) (rank : rk true (a+l) ≤ r')
    (cl : x+l ∈ CL (M.take b) k) (cr : a+l ∈ CL (M.take (a+u)) c)
    (f : StableFrame M x b a r u m) (hl : 0 < l) (lu : l < u)
    (left : Thin M (x+l)) (right : Thin M (a+l))
    (seen : CL (M.take (x+u)) (x+l) ≠ [])
    (eq : (valuation M).v (a+l) = (valuation (M.take b)).v (x+l))
    (low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l))
    (high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)) :
    ThinFrame M x b a r u l := by
  have := f.len
  have := f.size
  have al := f.gap.size
  have := f.before
  have map := f.link.cl (x+l) (by omega) (by rw [List.length_take];omega)
  rw [show x+l+(a-x) = a+l by omega] at map
  have ne : CL (M.take (a+u)) (a+l) ≠ [] := by rw [map];simp [seen]
  have st := Sibling.take (i:=b) H.std
  have xl : x+l < (M.take b).length := by rw [List.length_take];omega
  have xs := consistent st.1 st.2
  have xg := (hv _ f.size).1.1
  refine ⟨f.gap,f.before,f.len,f.size,lu,hl,left,right,f.link,f.lt,seen,?_,?_⟩
  · exact right.compare_prefix H.std hv safe al f.size cr cl left
      ((index_fixed H.std hv al.le ne).symm.trans eq) low
  apply right.no_outrun H hv h hh prior lower sharp small (by omega) rank (cl_vals xs xg xl)
  · rw [eq];exact left.prefix_bound H.std hv safe f.size cl
  rw [o_cl_eq xs xg xl,(output h hh (by omega) (rank.trans_lt small)).1,← eq] at high
  exact le_of_not_gt (fun h' => high.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))


#print axioms thin_frame
#print axioms ThinFrame.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
