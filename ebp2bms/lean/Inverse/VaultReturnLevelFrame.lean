import Inverse.VaultReturnDeepCases

/-! # Compare all the children of an internal column with non-increasing middle row -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem Level.sub_le (hs : standard M) (hg : Good3 M (valuation M))
    (ht : Twins M (valuation M)) (lev : Level M d)
    (hc : k ∈ CL M d) : (valuation M).v k ≤ (valuation M).v d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,rank⟩ := rk_std hs.1 hs.2
  have I := X.toSInv
  have ch := cl_mem_children hc
  have hk := (mem_children ch).2
  have dl := (mem_children ch).1.trans hk
  have h : Ready M (valuation M) rk d :=
    ⟨consistent hs.1 hs.2,rank,dl,fun j hj _ => hg.ot_v j hj,fun j hj _ => hg.ot_o j hj⟩
  have sm := (rank _ hk).1.trans (rank_at_child h hc)
  have le := lev.2 _ ch
  have zero : entry M 2 k = 0 := of_not_not fun hn => le.not_gt (row_two hs hc hn)
  have par := (mem_children_iff.mp ch).2
  have small := (rank _ dl).1
  by_cases z' : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos z'];exact z_le _
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hp⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero z')
    obtain ⟨ha,hgk,lt,_⟩ := par1_facts hp
    have path := anc0_par ha hgk.ne par
    have hw := (le1_window hk ha).mp (le1_par1_up (le1_self (by omega)) hp hk)
    have gd := (le1_window dl path).mpr
      (fun t hgt htd ne => hw t hgt (htd.trans (anc0_of_child ch)) ne)
    have high := strict_guard h gd (by intro e;subst g;omega) small
    have hot := opt h hk sm
    rw [(h.cons _ hk).2,vRhs,if_neg z',if_pos zero,hu]
    change sf (add (vOpt (valuation M) (Ytosk.par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hp]
    exact succ_le_of_lt high
  | some g =>
    obtain ⟨_,_,_,_,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨m,b,f⟩ := anchor X hu
      apply f.le h X J ht hu sm ch _ (anc0_par f.above f.earlier.ne par) (.refl d) small
      rintro ⟨hb,eq⟩
      have := lev.1
      have := e2_of_col eq
      omega
    rw [upgraded h hk sm z' zero hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk d
      (anc0_par ha hgk.ne par) (anc0_of_child ch) (mem_children ch).1.ne).2 small

theorem Level.prior_row (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p))) (bl : b < M.length)
    (level : Level M d) :
    ∀ e ∈ kids (M.take b) d, lev e ≤ (valuation (M.take b)).v d := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨dl,kl⟩ := mem_children (cl_mem_children hk)
  have := H.len
  have kb := kl
  rw [List.length_take] at kb
  have st := Sibling.take (i:=b) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 kl,lev_psi]
  obtain ⟨R,eq⟩ := short_cl H.std hv (by omega : b ≤ p) (by omega) d
  have hp : k ∈ CL (M.take p) d := by rw [eq];exact List.mem_append_left _ hk
  have lev : Level (M.take p) d := by
    refine ⟨by rw [entry_take M 2 (by omega),level.1],?_⟩
    intro j hj
    rw [children_take,List.mem_filter] at hj
    rw [entry_take M 1 (of_decide_eq_true hj.2 : j < p),entry_take M 1 (by omega)]
    exact level.2 _ hj.1
  have high := lev.sub_le (Sibling.take H.std) (hv _ (by omega : p < M.length)).1.1 ht hp
  rw [← index_fixed H.std hv bl.le (List.ne_nil_of_mem hk),
    index_fixed H.std hv (by omega) (List.ne_nil_of_mem hp)]
  exact (prior_v_le H.std hv (by omega) (by omega) (by omega)).trans high


structure LevelFrame (M : Mat) (x b a r u m : Nat) : Prop where
  gap : HeartGap M x a r u
  before : x < a
  len : x+u < b
  size : b < M.length
  inside : m < u
  pos : 0 < m
  left : Level M (x+m)
  right : Level M (a+m)
  link : BranchMap (M.take (x+u)) (M.take (a+u)) x (a-x) ((valuation (M.take b)).v x) ((valuation M).v a)
  lt : (valuation (M.take b)).v x < (valuation M).v a
  seen : CL (M.take (x+u)) (x+m) ≠ []
  first : ¬ Outrun (kids (M.take (a+u)) (a+m)) (kids (M.take b) (x+m))
  second : ¬ Outrun (kids (M.take b) (x+m)) (kids M (a+m))

variable {l : Nat}

structure LevelTail (M : Mat) (x b a u m l : Nat) (D F : List Nat) : Prop where
  old : ∃ A, CL (M.take (x+u)) (x+m) = A ++ [x+l] ∧
    CL (M.take (a+u)) (a+m) = A.map (· + (a-x)) ++ [a+l] ∧
    CL (M.take b) (x+m) = A ++ (x+l)::D ∧
    CL M (a+m) = A.map (· + (a-x)) ++ (a+l)::F
  low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  tail : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l) →
    ¬ Outrun (D.map (valuation (M.take b)).o) (F.map (valuation M).o)
  change : (valuation (M.take (a+u))).o (a+m) < (valuation M).o (a+m) →
    (valuation (M.take (a+u))).o (a+l) = (valuation M).o (a+l) → F ≠ []


set_option maxHeartbeats 800000 in
theorem LevelFrame.tail (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true a < rk true n) (sm : rk true (a+m) < rk true n)
    (f : LevelFrame M x b a r u m)
    (hh : Earlier M (valuation M) rk n) :
    ∃ l D F, LevelTail M x b a u m l D F := by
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
  refine ⟨l,D,F,⟨A,eq,map,ed,ef⟩,head_le (Outrun.cancel first),head_le sub,?_,?_⟩
  · intro e win
    rw [e] at sub
    exact sub (win.cons _)
  intro gain e nil
  have st := Sibling.take (i:=a+u) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];omega :
    a+m < (M.take (a+u)).length),(output h hh (by omega) sm).1,root,t2B,
    map,ef,nil,List.map_append,List.map_append,sf',List.map_singleton,List.map_singleton,e] at gain
  exact (lt_irrefl _ gain)





theorem level_frame (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : StableFrame M x b a r u m) (hl : 0 < l) (lu : l < u)
    (left : Level M (x+l)) (right : Level M (a+l))
    (seen : CL (M.take (x+u)) (x+l) ≠ [])
    (eq : (valuation M).v (a+l) = (valuation (M.take b)).v (x+l))
    (low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l))
    (high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)) :
    LevelFrame M x b a r u l := by
  have := f.len
  have := f.size
  have al := f.gap.size
  have := f.before
  have map := f.link.cl (x+l) (by omega) (by rw [List.length_take];omega)
  rw [show x+l+(a-x) = a+l by omega] at map
  have ne : CL (M.take (a+u)) (a+l) ≠ [] := by rw [map];simp [seen]
  have st := Sibling.take (i:=b) H.std
  have sa := Sibling.take (i:=a+u) H.std
  have xl : x+l < (M.take b).length := by rw [List.length_take];omega
  have ar : a+l < (M.take (a+u)).length := by rw [List.length_take];omega
  have xs := consistent st.1 st.2
  have ys := consistent sa.1 sa.2
  have xg := (hv _ f.size).1.1
  have yg := (hv _ al).1.1
  have dest := cl_vals xs xg xl
  refine ⟨f.gap,f.before,f.len,f.size,lu,hl,left,right,f.link,f.lt,seen,?_,?_⟩
  · apply no_outrun_below (cl_vals ys yg ar) dest _ (right.prior_row H hv ht al)
    rw [o_cl_eq ys yg ar,o_cl_eq xs xg xl,← ((index_fixed H.std hv al.le ne).symm.trans eq)] at low
    exact le_of_not_gt (fun h' => low.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))
  apply no_outrun_below dest (earlier_row h hh (by omega) sm) _ (left.prior_row H hv ht f.size)
  rw [o_cl_eq xs xg xl,(output h hh (by omega) sm).1,eq] at high
  exact le_of_not_gt (fun h' => high.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,h'⟩)))

#print axioms level_frame
#print axioms Level.prior_row
#print axioms LevelFrame.tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
