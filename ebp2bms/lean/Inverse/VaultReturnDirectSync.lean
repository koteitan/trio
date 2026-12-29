import Inverse.VaultReturnDirectCore

/-! # Evaluation on two aligned prefixes of an immediate return

The middle parents and backwards upgrades outside the right subtree
are strictly before the left root, even though the roots are adjacent
on the ancestor chain.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Immediate

theorem translated (f : Immediate M i k) (hik : i < k) (hl : k+s = M.length)
    (hi : entry M 2 i = 0) (hk : entry M 2 k = 0) (he : Aligned M i k s) :
    Lift M (M.take (i+s)) k i s := by
  have hs : 0 < s := by have := anc0_lt_len f.path hik.ne;omega
  have h := deep_left f hik he
  refine ⟨⟨hl,hk,?_⟩,⟨by rw [List.length_take];omega,by rw [entry_take M 2 (by omega),hi],?_⟩,
    ?_,?_,?_⟩
  · intro a ha
    apply path_of_depth (by omega)
    intro j hj hj'
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj.le
    have := (he u (by omega)).1
    have := h (i+u) (by omega) (by omega)
    omega
  · intro a ha
    apply path_of_depth (by omega)
    intro j hj hj'
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact h j hj (by omega)
  · intro a ha
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega)]
    exact (he a ha).1.symm
  · intro a ha
    rw [entry_take M 1 (by omega)]
    exact (he a ha).2.1.symm
  · intro a ha
    rw [entry_take M 2 (by omega)]
    exact (he a ha).2.2.symm

section
variable (H : Lift M (M.take (i+s)) k i s) (f : Immediate M i k) (hik : i < k)
include H f hik

theorem external_parents (hs : standard M) (ha : a < s) (hx : x < i) :
    par M 1 (k+a) = some x ↔ par (M.take (i+s)) 1 (i+a) = some x := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have hm := H.mid a ha
  rw [entry_take M 1 (by omega)] at hm
  have right := anc0_of_take (H.right.tree a ha)
  have left := f.path.trans (H.left.tree a ha)
  have eq {b c} (hb : b < i) (hc : c < i)
      (hp : par M 1 (k+a) = some b) (hq : par M 1 (i+a) = some c) : b = c := by
    have hb' := earlier_path left (anc0_of_par M 1 _ _ hp) hb.le
    have hc' := earlier_path right (anc0_of_par M 1 _ _ hq) hc.le
    obtain ⟨v,hv,hle,_⟩ := par1_near (hb'.trans right) (by omega) (by rw [← hm];exact par1_entry_lt hp)
    obtain ⟨w,hw,hle',_⟩ := par1_near (hc'.trans left) (by omega) (by rw [hm];exact par1_entry_lt hq)
    rw [hq] at hv
    rw [hp] at hw
    cases hv;cases hw;omega
  rw [par_take M 1 _ (by omega)]
  constructor
  · intro hp
    have := par1_entry_lt hp
    obtain ⟨b,hb⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (i+a))
    have hbi : b < i := by
      by_contra! h
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      have hb' := H.flip.weak (b:=r) ha (by rw [par_take M 1 _ (by omega),hb])
      rw [hp] at hb'
      cases hb';omega
    rwa [eq hx hbi hp hb]
  intro hq
  have := par1_entry_lt hq
  obtain ⟨b,hb⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (k+a))
  have hbk : b < k := by
    by_contra! h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have hb' := H.weak ha hb
    rw [par_take M 1 _ (by omega),hq] at hb'
    cases hb';omega
  rwa [← eq (f.weak (H.left.tree a ha) hb hbk) hx hb hq]

omit H f hik in
private theorem move_upgrade {u v : Nat} (hs : standard M) (hx : x < i)
    (hu : Anc0 M i u) (hv : Anc0 M i v) (hv' : Anc0 M i (v+1))
    (hl : v+1 < M.length) (hm : entry M 1 u = entry M 1 v)
    (hb : entry M 2 u = entry M 2 v)
    (hp : ∀ m, m < i → par M 1 u = some m → par M 1 v = some m)
    (h : upg M u = some x) : upg M v = some x := by
  have := hu.le
  have := hv.le
  obtain ⟨m,hmu,hmx,hc,he|⟨ha,_⟩⟩ := upg_spec h
  · omega
  have hxi := earlier_path hu ha hx.le
  have hz := (sInvXJ_std hs.1 hs.2).1.z2 u
  obtain ⟨h1,h2⟩ := upg_e12 h
  rw [hm] at hc
  apply upg_of_anc_target hl (by omega) (by omega)
    (hp m ((par_lt _ _ _ _ hmx).trans hx) hmu) hmx hc (hxi.trans hv) (by omega)
  rw [← e0_of_col hc]
  exact anc0_e0_lt (hxi.trans hv') (by omega)

theorem external_upgrade (hs : standard M) (ha : a < s) (hx : x < i) :
    upg M (k+a) = some x ↔ upg (M.take (i+s)) (i+a) = some x := by
  have hl := H.left.len
  by_cases h : a+1 < s
  · rw [upg_take M (by omega)]
    have hm := H.mid a ha
    have hb := H.bot a ha
    rw [entry_take M 1 (by omega)] at hm
    rw [entry_take M 2 (by omega)] at hb
    have parEq (m) (hn : m < i) := external_parents H f hik hs ha hn
    simp only [par_take M 1 (i+a) (by omega : i+a < i+s)] at parEq
    have hr := anc0_of_take (H.right.tree a ha)
    have hr' := anc0_of_take (H.right.tree (a+1) h)
    have hk := f.path.trans (H.left.tree a ha)
    have hk' := f.path.trans (H.left.tree (a+1) h)
    exact ⟨move_upgrade hs hx hk hr hr' (by omega) hm hb fun m hn => (parEq m hn).mp,
      move_upgrade hs hx hr hk hk' (by omega) hm.symm hb.symm fun m hn => (parEq m hn).mpr⟩
  have := H.right.len
  constructor <;> intro he <;> have := upg_succ_lt he <;> omega

theorem outside (hs : standard M) (hv : Prior M) :
    Lift.Outside M (M.take (i+s)) k i s (valuation M) (valuation (M.take (i+s))) ∧
    Lift.Outside (M.take (i+s)) M i k s (valuation (M.take (i+s))) (valuation M) := by
  have := H.left.len
  constructor
  · intro a ha x hx
    constructor
    · intro hp
      have hxi := f.weak (H.left.tree a ha) hp hx
      have eq := (external_parents H f hik hs ha hxi).mp hp
      exact ⟨eq,(read_prefix hs hv (by omega) (by omega) (by omega) (.inl eq)).symm⟩
    intro hu
    have hxi := f.upgrade (H.left.tree a ha) hu hx
    have eq := (external_upgrade H f hik hs ha hxi).mp hu
    exact ⟨eq,(read_prefix hs hv (by omega) (by omega) (by omega) (.inr eq)).symm⟩
  intro a ha x hx
  exact ⟨fun hp => ⟨(external_parents H f hik hs ha hx).mpr hp,
    read_prefix hs hv (by omega) (by omega) (by omega) (.inl hp)⟩,
    fun hu => ⟨(external_upgrade H f hik hs ha hx).mpr hu,
    read_prefix hs hv (by omega) (by omega) (by omega) (.inr hu)⟩⟩
end

theorem take (f : Immediate M i k) (hl : k < t) : Immediate (M.take t) i k := by
  have := (mem_children f.child).1
  refine ⟨?_,?_,?_,?_⟩
  · rw [children_take,List.mem_filter];exact ⟨f.child,decide_eq_true hl⟩
  · rw [entry_take M 1 (by omega),entry_take M 1 hl,f.mid]
  · rw [entry_take M 2 (by omega),f.zero]
  rw [entry_take M 2 hl,f.bottom]

theorem synced (hs : standard M) (hv : Prior M) (f : Immediate M i k)
    (hl : k+t ≤ M.length) (he : Aligned M i k t) : Synced M i k t := by
  have hik := (mem_children f.child).1
  have hi := f.zero
  have hk := f.bottom
  intro s hst u hus
  have ht := Sibling.take (i:=k+s) hs
  have len : (M.take (k+s)).length = k+s := by rw [List.length_take];omega
  have hp : Prior (M.take (k+s)) := by
    intro a ha
    rw [List.take_take,min_eq_left (by omega)]
    exact hv a (by omega)
  have f' := f.take (by omega : k < k+s)
  have hh : Aligned (M.take (k+s)) i k s := by
    intro a hu
    rw [entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 0 (by omega),entry_take M 0 (by omega),
      entry_take M 1 (by omega),entry_take M 1 (by omega),
      entry_take M 2 (by omega),entry_take M 2 (by omega)]
    exact he a (by omega)
  have H := translated f' hik len.symm (by rw [entry_take M 2 (by omega),hi])
    (by rw [entry_take M 2 (by omega),hk]) hh
  obtain ⟨ext,back⟩ := outside H f' hik ht hp
  have ht' := Sibling.take (i:=i+s) ht
  obtain ⟨ho,hv'⟩ := H.values (consistent ht.1 ht.2) (consistent ht'.1 ht'.2)
    (Classical.choose_spec (rk_std ht.1 ht.2)) ext back hus
  rw [List.take_take,min_eq_left (by omega)] at ho hv'
  exact ⟨ho.symm,hv'.symm⟩

#print axioms synced
end Immediate
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
