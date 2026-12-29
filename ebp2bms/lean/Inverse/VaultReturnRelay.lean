import Inverse.VaultReturnBlocks
import Ytosk.WfSrcC2a
import Ytosk.V3C2BumpOnlyStd

/-! # An upgrade from a grandchild into the next sibling

The old subscript V of the right sibling gives a common bound Om V.
The left weight reaches it through the upgrading grandchild. On the
right, only a final grandchild can attain it, and then only in the
last bump. Forward references use induction on the target rank.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked
open T Forest V3Main.SeedPF ACpF
open Principal (standard)
variable {M : Mat} {d i j p n k c m q : Nat} {rk : Bool → Nat → Nat}
  {ρ : Valn} {V : T}

namespace Relay

/-- A single maximal term can occur only at the end. In that case
ordinal addition absorbs every preceding term. -/
theorem last_sum {L : List Nat} {P : List T} {F : Nat → T}
    (hv : isOT (Om V) = true) (hs : L.Pairwise (· < ·))
    (hp : ∀ t ∈ P, isOT t = true ∧ t < Om V)
    (hf : ∀ x ∈ L, isOT (F x) = true ∧ F x ≤ Om V ∧
      (F x = Om V → L.getLast? = some x)) :
    sumN (P ++ L.map F) ≤ Om V ∧
    (sumN (P ++ L.map F) = Om V → ∃ x ∈ L, F x = Om V) := by
  by_cases hx : ∃ x ∈ L, F x = Om V
  · refine ⟨?_,fun _ => hx⟩
    obtain ⟨x,hx,he⟩ := hx
    obtain ⟨Q,hq⟩ := List.getLast?_eq_some_iff.mp ((hf _ hx).2.2 he)
    have priorTerm (t) (ht : t ∈ P ++ Q.map F) : isOT t = true ∧ t < Om V := by
      rcases List.mem_append.mp ht with hm|hm
      · exact hp _ hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have hh := hf b (by simp [hq,hb])
      refine ⟨hh.1,lt_of_le_of_ne hh.2.1 (fun eq => ?_)⟩
      have eb := Option.some.inj (((hf _ hx).2.2 he).symm.trans (hh.2.2 eq))
      rw [hq] at hs
      exact ((List.pairwise_append.mp hs).2.2 _ hb x (by simp)).ne eb.symm
    have hlt := WfSrcC2.sumN_lt_single (V:=V) (Y:=z) (l:=P ++ Q.map F)
      (fun _ h => (priorTerm _ h).1) (fun _ h => (priorTerm _ h).2)
    have ht : add (sumN (P ++ Q.map F)) (Om V) = Om V :=
      add_eq_right_of_head_lt ((WfT2Exp.head_le_self _).trans_lt hlt)
    rw [hq,List.map_append,List.map_singleton,← List.append_assoc,sumN_snoc,he,ht,sf_ot hv]
  · have hall (t) (ht : t ∈ P ++ L.map F) : isOT t = true ∧ t < Om V := by
      rcases List.mem_append.mp ht with hm|hm
      · exact hp _ hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      have hh := hf b hb
      exact ⟨hh.1,lt_of_le_of_ne hh.2.1 (fun eq => hx ⟨b,hb,eq⟩)⟩
    have hlt := WfSrcC2.sumN_lt_single (V:=V) (Y:=z) (l:=P ++ L.map F)
      (fun _ h => (hall _ h).1) (fun _ h => (hall _ h).2)
    exact ⟨hlt.le,fun h => (hlt.ne h).elim⟩

theorem weight_upper (hv : isOT V = true) (hz : z < V)
    (hb : ∀ c ∈ children M j, col M c = bump M j → ∀ k ∈ children M c,
      isOT (ρ.o k) = true ∧ ρ.o k ≤ Om V ∧
      (ρ.o k = Om V → (children M c).getLast? = some k ∧ (children M j).getLast? = some c)) :
    bumpW M ρ j ≤ Om V := by
  have hV := isOT_psi_zz hv
  have he : omega (Om V) = Om V := omega_psi_zz hz.ne' hV
  have hb' (c) (hc : c ∈ children M j) :
      isOT (bumpTerm M ρ j c) = true ∧ bumpTerm M ρ j c ≤ Om V ∧
        (bumpTerm M ρ j c = Om V → (children M j).getLast? = some c) := by
    unfold bumpTerm
    split
    · rename_i h
      have hi := hb c hc h
      have ht := last_sum (P:=[]) (F:=ρ.o) hV (children_sorted M c) (by simp)
        (fun k hk => ⟨(hi _ hk).1,(hi _ hk).2.1,fun e => ((hi _ hk).2.2 e).1⟩)
      simp only [List.nil_append] at ht
      have ho := isOT_sumN ((children M c).map ρ.o) (by
        rw [List.forall_mem_map]; exact fun k hk => (hi _ hk).1)
      refine ⟨isOT_omega ho,(omega_le_omega ho hV ht.1).trans_eq he,?_⟩
      intro eq
      have hsum := ht.1.eq_or_lt.resolve_right (fun hlt =>
        (omega_lt_omega ho hV hlt).ne (eq.trans he.symm))
      obtain ⟨k,hk,hk'⟩ := ht.2 hsum
      exact ((hi k hk).2.2 hk').2
    exact ⟨rfl,z_le _,fun h => ((z_lt_psi _ _ _).ne h).elim⟩
  have ho : ∀ t ∈ one :: (children M j).map (bumpTerm M ρ j), isOT t = true := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rfl
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    exact (hb' _ hc).1
  have ht := last_sum (P:=[one]) (F:=bumpTerm M ρ j) hV (children_sorted M j)
    (by intro t ht; rw [List.mem_singleton.mp ht];exact ⟨rfl,psi_lt_psi_z_iff.mpr (.inl hz)⟩) hb'
  exact (omega_le_omega (isOT_sumN _ ho) hV ht.1).trans_eq he

def Link (M : Mat) (d j : Nat) : Prop :=
  ∃ c k, c ∈ children M d ∧ col M c = bump M d ∧ k ∈ children M c ∧
    k+1 = j ∧ upg M k = some j

theorem weight_lower (H : Data M p) (hj : j < p) (h : Link M d j) :
    Om ((valuation (M.take p)).v j) ≤ bumpW (M.take p) (valuation (M.take p)) d := by
  obtain ⟨c,k,hc,he,hk,rfl,hu⟩ := h
  have hs := Sibling.take (i:=p) H.std
  have hc' := consistent hs.1 hs.2
  have hck := (mem_children hk).1
  have hdc := (mem_children hc).1
  have hkm : k < (M.take p).length := by rw [lenT H.len];omega
  have hct : c ∈ children (M.take p) d := by
    rw [children_take];exact List.mem_filter.mpr ⟨hc,decide_eq_true (by omega)⟩
  have hkt : k ∈ children (M.take p) c := by
    rw [children_take];exact List.mem_filter.mpr ⟨hk,decide_eq_true (by omega)⟩
  have hbt : col (M.take p) c = bump (M.take p) d := by
    rw [col_take _ (by omega),bump_take _ (by omega),he]
  have hut : upg (M.take p) k = some (k+1) := by rw [upg_take M hj,hu]
  have he2 : entry (M.take p) 2 k = 0 := by
    have := (sInvXJ_std hs.1 hs.2).1.z2 k
    have := (upg_e12 hut).2
    omega
  have hv := v_upg_eq hc' hkm (upg_e12 hut).1 he2 hut (vOpt_ot H.pre hkm)
    (fun _ _ _ _ hm => H.pre.ot_o _ (mem_children hm).2)
  obtain ⟨y,hy⟩ := o_psi_sub hc' hkm
  rw [sf_ot (H.pre.ot_v _ hkm),hv] at hy
  apply le_trans _ (T2SrcLeaf.child_sum_le_bumpW H.pre hct hbt)
  have hot : ∀ t ∈ (children (M.take p) c).map (valuation (M.take p)).o, isOT t = true := by
    rw [List.forall_mem_map]
    exact fun _ h => H.pre.ot_o _ (mem_children h).2
  apply le_trans _ (T2SrcLeaf.mem_le_sumN hot (List.mem_map_of_mem hkt))
  rw [hy]
  exact psi_le_psi_arg (z_le _)

/-- The induction hypothesis is deliberately asymmetric. The previous
matrix supplies the left subscript, even if its full call has higher rank. -/
def Before (M : Mat) (p : Nat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {i d j}, Neighbors M i d j → rk false j < r →
    (valuation M).v j ≤ (valuation (M.take p)).v d

theorem low_subscript (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk false q))
    (hm : rk false m < rk true i) (hq : q ∈ children M m)
    (hb : d ∈ children M q) (he : col M d = bump M q) (hc : k ∈ children M d)
    (hrk : rk false k < rk false q) (hrq : rk false q < rk true i) (hl : entry M 1 k < entry M 1 q) : (valuation M).v k ≤ (valuation M).v m := by
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have hdk := (mem_children_iff.mp hc).2
  have hqd := (mem_children_iff.mp hb).2
  have hmq := (mem_children_iff.mp hq).2
  have hd := bump_e1 he
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne hdk
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hle := X.r1s _ _ hmq
  have hmd := (anc0_of_child hq).trans (anc0_of_child hb)
  have hmk := hmd.trans (anc0_of_child hc)
  have above (g) (ha : Anc0 M g k) (hneq : g ≠ k) (hl' : entry M 1 g ≤ entry M 1 k) : Anc0 M g m :=
    anc0_par (anc0_par (anc0_par ha hneq hdk)
      (by intro h;subst g;omega) hqd) (by intro h;subst g;omega) hmq
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt (valuation M) (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      have ha' := above b ha.above ha.earlier.ne hb'.le
      have nh : ¬ (d ∈ children M b ∧ col M d = bump M b) := by
        intro nh
        have := bump_e1 nh.2
        omega
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have eq := ha.eq.symm.trans ha.shape
      have := e1_of_col eq
      have := e2_of_col eq
      have := X.z2 (k+1)
      have := par1_entry_lt ha.par
      have := ha.earlier
      have nn : Neighbors M u b (k+1) :=
        ⟨ha.left,ha.right,by omega,ha.next,ha.eq,by omega,by omega⟩
      have small := (((h.rank k hk).2.2 hz).2.1 h₂ _ hu).trans hrk
      have := H.len
      have hg := (grow H h hh (by omega : b < p)).2 (oldrank.trans_lt hm)
      rw [upgraded h hk hr hz h₂ hu]
      exact ((ih nn small).trans hg).trans (spine'.2 hm)
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk m
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm


/-- The high grandchild either reads the immediate successor of the
parent subscript, or refers to the next sibling of j. -/
theorem high_subscript (H : Data M p) (h : Ready M (valuation M) rk n)
    (ih : Before M p rk (rk false j)) (nn : Neighbors M i d j)
    (hv : (valuation M).v i < (valuation (M.take p)).v j)
    (hc : c ∈ children M j) (he : col M c = bump M j) (hk : k ∈ children M c)
    (hrk : rk false k < rk false j) (hr : rk false j < rk true n)
    (hl : entry M 1 j ≤ entry M 1 k) :
    (valuation M).v k ≤ (valuation (M.take p)).v j := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hkm := (mem_children hk).2
  have hkj := (mem_children hc).1.trans (mem_children hk).1
  have hji := (mem_children_iff.mp nn.right).2
  have hpar := par1_of_child hji nn.above
  have h₂ := (X.loc.2.2.2 j c k hc he hk hl).1
  have heq := le_antisymm (X.loc.2.1 c k (e2_of_col he) hk) ((bump_e1 he).le.trans hl)
  have hp := par1_same_of_eq hkm (mem_children_iff.mp hk).2 heq (t_bump_par1 hc he hpar)
  have := nn.above
  have h₁ : entry M 1 k ≠ 0 := by omega
  cases hu : upg M k with
  | none =>
    have ho := opt h hkm (hrk.trans hr)
    rw [(h.cons _ hkm).2,vRhs,if_neg h₁,if_pos h₂,hu]
    change sf (add (vOpt (valuation M) (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ ho,sf_ot (isOT_succ ho),hp]
    exact succ_le_of_lt hv
  | some e =>
    obtain ⟨m,hp',hne,_,he'|⟨ha,hl'⟩⟩ := upg_facts hu
    rw [hp] at hp'; cases hp'
    · subst e
      obtain ⟨u,b,an⟩ := anchor X hu
      have hbp := (mem_children_iff.mp an.left).2
      have hi := an.par.symm.trans hp
      cases hi
      have hjk := (anc0_of_child hc).trans (anc0_of_child hk)
      have hbj : b = j := by
        by_contra ne
        rcases anc0_total an.above hjk with hb|hb
        · exact (mem_children an.left).1.not_ge (anc0_par hb ne hji).le
        exact (mem_children nn.right).1.not_ge (anc0_par hb (Ne.symm ne) hbp).le
      subst b
      have eq := an.eq.symm.trans an.shape
      have := e1_of_col eq
      have := e2_of_col eq
      have := X.z2 (k+1)
      have next : Neighbors M i j (k+1) :=
        ⟨an.left,an.right,by omega,an.next,an.eq,by omega,by omega⟩
      rw [upgraded h hkm (hrk.trans hr) h₁ h₂ hu]
      exact ih next ((((h.rank k hkm).2.2 h₁).2.1 h₂ _ hu).trans hrk)
    rw [hp] at hp'; cases hp'
    have hac := anc0_par ha hl'.ne (mem_children_iff.mp hk).2
    have nec : e ≠ c := by
      intro eq
      subst e
      rw [(mem_children_iff.mp hc).2] at hne
      have := (mem_children nn.right).1
      cases hne;omega
    have haj := anc0_par hac nec (mem_children_iff.mp hc).2
    have hej : e = j := by
      by_contra h
      exact (par_lt _ _ _ _ hne).not_ge (anc0_par haj h hji).le
    subst e
    exact (H.inv.uab k j hu (by omega) c hc he (anc0_of_child hk)).elim

/-- An upper bound for the right weight, independent of the shape
of the sibling on the left. -/
theorem right_weight (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ih : Before M p rk (rk false j))
    (nn : Neighbors M i d j) (hj : j < p) (hr : rk false j < rk true n) :
    bumpW M (valuation M) j ≤ Om ((valuation (M.take p)).v j) := by
  have hs := Sibling.take (i:=p) H.std
  obtain ⟨r,hr'⟩ := rk_std hs.1 hs.2
  have old := nn.old hj
  have hjm := (mem_children nn.right).2
  have hji := (mem_children_iff.mp nn.right).2
  have hp := par1_of_child hji nn.above
  have hp' := par1_of_child (mem_children_iff.mp old.right).2 old.above
  have eq := read_step H hj (mem_children nn.right).1 (.inl hp)
  have ht := (mem_children old.right).2
  have hv : (valuation M).v i < (valuation (M.take p)).v j := by
    rw [eq]
    exact v_par1_lt (consistent hs.1 hs.2) H.pre hr' _ j i le_rfl ht
      (by have := old.above;omega) hp'
  have := nn.above
  have := nn.last
  have hj1 : entry M 1 j ≠ 0 := by omega
  have hhj := (h.rank j hjm).2.2 hj1
  have hi := (hhj.1 i hp).trans hr
  apply weight_upper (H.pre.ot_v _ ht) ((z_le _).trans_lt hv)
  intro c hc he k hk
  have hm := (mem_children hk).2
  have huo := hhj.2.2 (by omega) c hc he k hk
  have hu := (h.rank k hm).1.trans huo
  have ho := h.out _ hm (huo.trans hr)
  refine ⟨ho,?_⟩
  rcases lt_or_ge (entry M 1 k) (entry M 1 j) with hl|hl
  · have low := low_subscript H h hh ih hi nn.right hc he hk hu hr hl
    obtain ⟨y,hy⟩ := o_psi_sub h.cons hm
    rw [sf_ot (h.sub _ hm (hu.trans hr))] at hy
    have ht' : (valuation M).o k < Om ((valuation (M.take p)).v j) := by
      rw [hy]
      exact psi_lt_psi_z_iff.mpr (.inl (low.trans_lt hv))
    exact ⟨ht'.le,fun e => (ht'.ne e).elim⟩
  obtain ⟨_,hno,lasts⟩ := (sInvXJ_std H.std.1 H.std.2).1.loc.2.2.2 j c k hc he hk hl
  have high := high_subscript H h ih nn hv hc he hk hu hr hl
  rw [o_nochild h.cons hm hno (h.sub _ hm (hu.trans hr))]
  exact ⟨le_psi_sub high,fun _ => lasts⟩

theorem linked (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (ih : Before M p rk (rk false j))
    (nn : Neighbors M i d j) (hj : j < p) (hr : rk false j < rk true n)
    (link : Link M d j) : (valuation M).v j ≤ (valuation (M.take p)).v d := by
  have old := nn.old hj
  have hs := Sibling.take (i:=p) H.std
  have ht := (mem_children old.left).2
  have hi := H.pre.ot_v _ ((mem_children old.left).1.trans ht)
  have he := old.same
  rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at he
  have := old.above
  have := old.last
  have hp := par1_of_child (mem_children_iff.mp old.left).2
    (show entry (M.take p) 1 i < entry (M.take p) 1 d by omega)
  have left := subscript (consistent hs.1 hs.2) ht (by omega) (by omega) hp hi (left_pieces H d)
  have hp' := par1_of_child (mem_children_iff.mp nn.right).2 nn.above
  have eq := read_step H hj (mem_children nn.right).1 (.inl hp')
  have := nn.above
  have := nn.last
  have hrp := right_pieces h nn hr
  rw [subscript h.cons (mem_children nn.right).2 (by omega) (by omega) hp'
    (by rw [eq];exact hi) hrp,left,eq,← bump_weight hrp,← bump_weight (left_pieces H d)]
  exact add_le_add_left _ ((right_weight H h hh ih nn hj hr).trans (weight_lower H hj link))

/-- Induction is on the rank of the right subscript. Only pairs without
a direct reference from the left grandchild require a list comparison. -/
def Unlinked (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ i d j, Neighbors M i d j → j < p → rk false j < rk true n →
    ChgX M p false j → topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation (M.take p)).v j < (valuation M).v j → ¬ Link M d j →
      (valuation M).v j ≤ (valuation (M.take p)).v d

theorem across (H : Data M p) (hv : Prior M) (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (rest : Unlinked M p n rk) : Before M p rk (rk true n) := by
  suffices ∀ r, r ≤ rk true n → Before M p rk r by
    intro a b c nn hr
    exact this _ le_rfl nn hr
  intro r
  induction r with
  | zero => intro _ _ _ _ hr;omega
  | succ r ih =>
    intro hr i d j nn hlt
    have prev : Before M p rk (rk false j) := by
      intro a b c neighbors small
      exact ih (by omega) neighbors (by omega)
    by_contra! hfail
    obtain ⟨hj,hn⟩ := crossing H hv nn hfail
    have h' := nn.old hj
    have hg := (ht i d j h'.left h'.right h'.lt h'.next h'.same h'.above h'.last).trans_lt hfail
    have hc : ChgX M p false j := by
      by_contra he
      exact hg.ne ((H.agree hj).2 he).symm
    have I := H.inv
    have top := (chg_struct H.len I.r0p I.z2 I.sibDec I.z1c I.uat I.uab hc).1 rfl hj
    apply hfail.not_ge
    by_cases link : Link M d j
    · exact linked H h hh prev nn hj (by omega) link
    exact rest i d j nn hj (by omega) hc top.1 hn hg link

/-- A grandchild reaching the middle level of its grandparent. -/
def High (M : Mat) (d : Nat) :=
  ∃ c k, c ∈ children M d ∧ col M c = bump M d ∧ k ∈ children M c ∧
    entry M 1 d ≤ entry M 1 k

theorem high_links (hs : standard M) (nn : Neighbors M i d j) (hd : High M d) : Link M d j := by
  obtain ⟨c,k,hc,he,hk,hdk⟩ := hd
  have X := (sInvXJ_std hs.1 hs.2).1
  have hi := (mem_children nn.left).1
  have hdc := (mem_children hc).1
  have hck := (mem_children hk).1
  have hj := (mem_children nn.right).2
  have hdj := nn.lt
  have hdk' := (anc0_of_child hc).trans (anc0_of_child hk)
  have hkj : k < j := by
    by_contra! h
    exact not_anc_sib nn.left nn.right hdj.ne (anc_between hdk' j hdj.le h)
  obtain ⟨h₂,hno,hlk,hlc⟩ := X.loc.2.2.2 d c k hc he hk hdk
  have last : k+1 = j := by
    have hij := anc_between (anc0_of_child nn.right) (j-1) (by omega) (by omega)
    obtain ⟨u,hu,ha⟩ := child_toward hij (by omega) (by omega)
    have hud : u = d := by
      have := ha.le
      rcases lt_trichotomy u d with h|h|h
      · exact (not_anc_sib hu nn.left h.ne (anc_between ha d h.le (by omega))).elim
      · exact h
      have := nn.next _ hu h
      omega
    subst u
    have hca := anc0_last_child hlc ha (by omega) (by omega)
    have := anc0_leaf hno (anc0_last_child hlk hca (by omega) (by omega))
    omega
  refine ⟨c,k,hc,he,hk,last,?_⟩
  have hk1 := le_antisymm (X.loc.2.1 c k (e2_of_col he) hk) ((bump_e1 he).le.trans hdk)
  have hdj1 : entry M 1 d = entry M 1 j := congrArg (fun x => x.2.1) nn.same
  have ha := nn.above
  have hp := par1_of_child (mem_children_iff.mp nn.right).2 ha
  have hkpar := par1_same_of_eq (mem_children hk).2 (mem_children_iff.mp hk).2 hk1
    (t_bump_par1 hc he (par1_of_child (mem_children_iff.mp nn.left).2 (by omega)))
  have hi2 : entry M 2 i = 0 := by
    by_contra h
    have := X.z2 i
    have := X.loc.2.1 i j (by omega) nn.right
    omega
  have hjcol : col M j = (entry M 0 i + 1,entry M 1 k,entry M 2 i + 1) := by
    rw [col_eq_entries,X.r0p _ _ (mem_children_iff.mp nn.right).2,nn.last,hi2,hk1,
      bump_e1 he,hdj1]
  unfold upg
  rw [if_neg (by omega),hkpar]
  simp only [last,hp,hjcol,if_true,and_self]


theorem raw_order (hs : standard M) (nn : Neighbors M i d j) :
    seqLtB (subT M d) (subT M j) = false := by
  obtain ⟨a,A,B,he⟩ := pred_split (children_sorted M i) nn.left nn.right nn.lt
  obtain ⟨hlt,ha,_,hno⟩ := split_consec (children_sorted M i) he
  have : d = a := by
    rcases lt_trichotomy d a with h|h|h
    · exact (hlt.not_ge (nn.next _ ha h)).elim
    · exact h
    exact (hno d nn.left ⟨h,nn.lt⟩).elim
  exact this.symm ▸ S1_std hs.1 i A B a j he

/-- The first two descendants already force a high grandchild on the left.
Use the two comparisons in V3EqSibS1 after reducing the right side by BumpOnly. -/
theorem high_left {b' c : Nat} (hs : standard M) (nn : Neighbors M i b' c)
    (hh : High M c) : High M b' := by
  obtain ⟨j,k,hj,hjb,hk,hle⟩ := hh
  have X := (sInvXJ_std hs.1 hs.2).1
  have hR0 := X.r0p
  have hZ1 := X.loc.2.1
  have hZ2 := X.z2
  have only := AC2.bumpOnly_std hs.1 hs.2 c j k hj hjb hk hle
  have hc1ch := first_child hj
  have heq : c+1 = j := by simpa [only] using hc1ch
  subst j
  have hchild := first_child hk
  have hc1 := (mem_children_iff.mp hc1ch).2
  have hj1 := (mem_children_iff.mp hchild).2
  have he1j := bump_e1 hjb
  have he2j : entry M 2 (c+1) = 1 := e2_of_col hjb
  have he1k : entry M 1 c ≤ entry M 1 (c+1+1) := by
    have h := AQS.sib_colLe X.loc.1 hchild hk (mem_children hk).1
    have hu := hR0 _ _ hj1
    have hv := hR0 _ _ (mem_children_iff.mp hk).2
    unfold colLe at h
    rw [entry_col M k,entry_col M (c+1+1)] at h
    simp only at h
    omega
  have hcl := (mem_children hchild).2
  have hcolb' := nn.same
  have he1b'c : entry M 1 b' = entry M 1 c := congrArg (fun t => t.2.1) hcolb'
  have he2b'1 : entry M 2 b' = 1 := (congrArg (fun t => t.2.2) hcolb').trans nn.last
  have he0b' : entry M 0 b' = entry M 0 c := congrArg Prod.fst hcolb'
  have hS := raw_order hs nn
  have hsubc : subT M c = col M c :: col M (c + 1) :: col M (c + 1 + 1) ::
      (M.drop (c + 1 + 2)).takeWhile (fun q => decide (entry M 0 c < q.1)) := by
    unfold subT
    have hc1M : c + 1 < M.length := by omega
    have hc2M : c + 1 + 1 < M.length := by omega
    have h1 := hR0 (c + 1) c hc1
    have h2 := hR0 (c + 1 + 1) (c + 1) hj1
    rw [List.drop_eq_getElem_cons hc1M, ← col_getElem' hc1M, List.takeWhile_cons,
      List.drop_eq_getElem_cons hc2M, ← col_getElem' hc2M, List.takeWhile_cons]
    simp only [entry_col] at h1 h2 ⊢
    simp [h1, h2]
  rw [hsubc, ← hcolb'] at hS
  obtain ⟨hb1M, hb1e, hS2⟩ := subT_second hS
  have hb1 := par0_next hb1e
  have hb1ch : b' + 1 ∈ children M b' := mem_children_iff.mpr ⟨hb1M, hb1⟩
  have he0b1 := hR0 (b' + 1) b' hb1
  have he1b1 : entry M 1 (b' + 1) ≤ entry M 1 b' := hZ1 b' (b' + 1) he2b'1 hb1ch
  have he2b1 := hZ2 (b' + 1)
  rcases tw_drop M (b' + 1) (fun q => decide (entry M 0 b' < q.1)) with h0 | ⟨_, _, he⟩
  · rw [h0] at hS2; simp [seqLtB] at hS2
  rw [he] at hS2
  obtain ⟨hlt1, heq1⟩ := seqLtB_cons_false hS2
  have hlt1' := colLtB_false hlt1
  rw [entry_col M (b' + 1), entry_col M (c + 1)] at hlt1'
  simp only at hlt1'
  have he0c1 := hR0 (c + 1) c hc1
  have hcolb1 : col M (b' + 1) = col M (c + 1) := by
    rw [entry_col M (b' + 1), entry_col M (c + 1)]; simp only [Prod.mk.injEq]; omega
  have hS3 := heq1 hcolb1
  rcases tw_drop M (b' + 1 + 1) (fun q => decide (entry M 0 b' < q.1)) with h0 | ⟨hb2M, hp2, he2⟩
  · rw [h0] at hS3; simp [seqLtB] at hS3
  rw [he2] at hS3
  have hlt2 := colLtB_false (seqLtB_cons_false hS3).1
  have he0k := hR0 (c + 1 + 1) (c + 1) hj1
  rw [entry_col M (b' + 1 + 1), entry_col M (c + 1 + 1)] at hlt2
  simp only at hlt2
  have hb2e : entry M 0 (b' + 1) < entry M 0 (b' + 1 + 1) := by omega
  have hb2 := par0_next hb2e
  have hb2ch : b' + 1 + 1 ∈ children M (b' + 1) := mem_children_iff.mpr ⟨hb2M, hb2⟩
  have he1b2 : entry M 1 (b' + 1 + 1) ≤ entry M 1 (b' + 1) := hZ1 (b' + 1) (b' + 1 + 1) (by omega) hb2ch
  have he0b2 := hR0 _ _ hb2
  have hcolbb : col M (b' + 1) = bump M b' := by
    rw [entry_col M (b' + 1)]; show _ = (entry M 0 b' + 1, entry M 1 b', 1); simp only [Prod.mk.injEq]; omega
  exact ⟨_,_,hb1ch,hcolbb,hb2ch,by omega⟩
/-- Only the case with low grandchildren on both sides needs a
comparison of blocks. -/
structure Low (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) : Prop where
  grand : ∀ i d j, Neighbors M i d j → j < p → rk false j < rk true n →
    ChgX M p false j → topped (M.take p) j = true → ¬ EqBlock M d j (M.length-j) →
    (valuation (M.take p)).v j < (valuation M).v j →
    ¬ High M d → ¬ High M j →
      Dominates (blocks (M.take p) (valuation (M.take p)) d) (blocks M (valuation M) j)
  adjacent : ∀ A d j C, CL M n = A ++ d::j::C → j < p → C.length ≤ 1 →
    j ∈ CL (M.take p) n → ChgX M p true j →
    (valuation (M.take p)).o j < (valuation M).o j → col M d = col M j →
    (valuation M).v d = (valuation M).v j → upg M j ≠ some (j+1) → CL M j ≠ [] →
    ¬ EqBlock M d j (M.length-j) →
      Divergence.Ordered ((valuation M).v j) (Divergence.kids M d) (Divergence.kids M j)
  returning : ∀ (A : List Nat) j d k, CL (M.take p) n = A ++ [j] →
    (valuation (M.take p)).o j < (valuation M).o j → (valuation M).v n < (valuation M).v j →
    Reentry M n j d k → rk true k < rk true n → (valuation M).v k = (valuation M).v n →
    CL M k ≠ [] → ¬ Matched M n k →
      Divergence.Ordered ((valuation M).v n) (Divergence.kids (M.take p) n) (Divergence.kids M k)

theorem Low.suffice (H : Data M p) (hv : Prior M)
    (htw : Twins (M.take p) (valuation (M.take p))) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (test : Low M p n rk) :
    Rise M p rk n ∧ HardTies M p n ∧ HardReturns M p n rk := by
  refine ⟨?_,?_,?_⟩
  · have hrest : Unlinked M p n rk := by
      intro i d j nn hj hr hc ht hd hu hno
      have low : ¬ High M d := fun hx => hno (high_links H.std nn hx)
      exact block_bound H h nn hj hr (test.grand _ _ _ nn hj hr hc ht hd hu low
        (fun hx => low (high_left H.std nn hx)))
    intro i d j nn _ hr _ _ _ _
    exact across H hv htw h hh hrest nn hr
  · intro A d j C he hj hC hp hc hu hcol hv hn hne hd _ y w hy hw
    have ho := test.adjacent _ _ _ _ he hj hC hp hc hu hcol hv hn hne hd
    have hle := Divergence.tied_le h hh (by simp [he] : d ∈ CL M n) (by simp [he]) hv ho
    rw [hy,hw] at hle
    exact le_of_not_gt (fun hlt => hle.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨hv,hlt⟩)))
  · intro A j d k y w he hu hr hk hl hv hem _ _ _ _ _ hm _ _ _
    have ho := test.returning A j d k he hu hr hk hl hv hem hm
    exact return_le H h hh (by simp [he] : j ∈ CL (M.take p) n)
      (mem_children hk.2.1).2 hl hv ho

def LowChecks := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → Low M p n rk

theorem complete_of_low (checks : LowChecks) : Complete :=
  complete (fun M p H hv ht rk n h hh => (checks M p H hv ht rk n h hh).suffice H hv ht h hh)

#print axioms right_weight
#print axioms linked
#print axioms across
#print axioms high_links
#print axioms high_left
#print axioms complete_of_low

end Relay
end Ytosk.Inverse.Extension.Walk.Ranked
