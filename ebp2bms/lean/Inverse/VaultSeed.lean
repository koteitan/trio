import Inverse.VaultStep

/-! # The index-zero parent and the first diagonal term under two outer nodes -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels Arbor
open Normal (block feed omega_ot omega_psi many)
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t g : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

theorem parent (h : Branch g 0 (idx 0) (d+1) A e y) (hp : Badge.Located P d)
    (hs : standard (cap (P ++ block 0 d A) e)) :
    par (cap (P ++ block 0 d A) e) 1 (P ++ block 0 d A).length = some 0 := by
  let N := cap (P ++ block 0 d A) e
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N (P ++ block 0 d A).length = (e,1,0) := Blocks.col_right _ [(e,1,0)] 0
  have he : N.take (P ++ block 0 d A).length = P ++ block 0 d A := List.take_left
  have hh : col N P.length = (d,1,0) := by
    rw [← col_take _ (by simp [block] : P.length < (P ++ block 0 d A).length),he]
    exact Blocks.col_right _ (block 0 d A) 0
  obtain ⟨p,ht⟩ := hp hi (Levels.front he)
  have hl : P.length < N.length := by simp [N,cap,block]
  have hx := ht.parent_one hi hl hh
  change par N 1 _ = _
  rw [par,e1_of_col hc]
  apply h.climb_to (N:=N) (P:=P) (s:=0) (z₀:=0) (d:=d) rfl he (e0_of_col hc) (Nat.lt_succ_self _)
  intro m hm
  have hn := ht.prev
  rw [par,ht.parent (e0_of_col hh),e1_of_col hh] at hx
  cases m with
  | zero => omega
  | succ m =>
    rw [climb,if_neg (by rw [decide_eq_true_eq,e1_of_col hh];decide),ht.parent (e0_of_col hh)]
    exact (climb_chain_iff _ _ (par_lt _ _) 0 m p (by omega)).mpr
      ((climb_chain_iff _ _ (par_lt _ _) 0 (P.length+1) p (by omega)).mp hx)

theorem lift_drop (ha : isOT a = true) (hl : y ≤ b) (hn : b ≠ z)
    (ho : isOT (psi a (app b (node 0 y)) z) = true)
    (hc : cof y = .big z) (ht : Normal.Tail z y) (hv : isOT (node 0 v) = true)
    (hh : Ramp.Close (idx 0) y v) (hu : v ≤ fs y one) :
    cof (app b (node 0 y)) = .big z ∧ Normal.Tail z (app b (node 0 y)) ∧
    isOT (psi a (app b (node 0 v)) z) = true ∧
    Ramp.Close a (app b (node 0 y)) (app b (node 0 v)) ∧
    app b (node 0 v) ≤ fs (app b (node 0 y)) one := by
  have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
  have hx := isOT_arg ho
  have hg := isOT_app_right hx
  have he : feed a b 0 y = app b (node 0 y) := step_append hg hx (fun h => (hl.not_gt h).elim)
  have hf : Ramp.Edge a b b 0 y := .inl ⟨fun e => (hn e).elim,.inl
    ⟨hg,by rw [he];exact ho,hx,hx,fun _ h => (hl.not_gt h).elim,fun e => (hn e).elim⟩⟩
  obtain ⟨hf',hl'⟩ := hf.close ha hv hh
  have hu' := hf.bound hc (Hole.idx_pos _) ht hv hu
  have he' : feed a b 0 v = app b (node 0 v) :=
    step_append hv hf'.ordered (fun h => ((hh.soft.1.trans_le hl).not_gt h).elim)
  have hto := hf'.parent
  have htt := hf.tail ht hy (not_succ_of_cof_big hc)
  rw [he'] at hto
  rw [he] at htt
  rw [he,he'] at hl' hu'
  exact ⟨by rw [cof_app _ (by simp [node])];exact cof_psi_pass hy hc (Hole.idx_pos 0),
    htt,hto,hl',hu'⟩

variable {m l : T}

def Shallow (m y : T) : Prop :=
  y ≤ m ∨ ∃ p u, p ≤ m ∧ High p ∧ y = app p u ∧ head u < Om (succ (idx 0))

theorem upper_frame (h : Shallow m y) (hl : m ≤ b) (hn : b ≠ z)
    (ho : isOT (psi a (app b (node 0 y)) z) = true) :
    Normal.Frame a b b 0 y ∧ feed a b 0 y = app b (node 0 y) := by
  have hh := isOT_arg ho
  have ht := isOT_app_right hh
  have hf : b < y → Om a < node 0 y → hiP (idx 0) y = b ∧ loP (idx 0) y ≠ z := by
    intro hv _
    rcases h with h|⟨p,u,hp,hg,he,hu⟩
    · exact (hl.not_gt (hv.trans_le h)).elim
    have hl := hp.trans hl
    have he' : split y (psi (succ (idx 0)) z z) = (p,u) := by
      rw [he];apply split_app_of _ (.inr hu)
      intro q hq
      exact (hg q hq).not_gt
    have hn' : u ≠ z := by intro h;rw [h,app_z_right] at he;exact hl.not_gt (hv.trans_eq he)
    have hb : p = b := by
      by_contra hn
      obtain ⟨w,rfl,hw,hw'⟩ := between_app (A := p) (x := z) (y := u)
        (by simpa using hl.lt_of_ne hn) (hv.le.trans_eq he)
      have hw'' : head w ∈ summands (app p w) := by
        rw [summands_app]; apply List.mem_append_right
        cases w with
        | z => exact (lt_irrefl _ hw).elim
        | psi => exact List.mem_cons_self
      have hu' : head u ∈ summands u := by
        cases u with
        | z => contradiction
        | psi => exact List.mem_cons_self
      have hm := lo_summands_lt ht
      rw [he'] at hm
      have hg : head w ≤ head u := by
        rcases hw'.eq_or_lt with h|h
        · rw [h]
        exact head_le_of_lt h
      exact (summand_ge_of_app hh hw'').not_gt (hg.trans_lt (hm _ hu'))
    rw [hiP,loP,he']
    exact ⟨hb,hn'⟩
  have he : feed a b 0 y = app b (node 0 y) := step_append ht hh hf
  exact ⟨⟨ht,by rw [he];exact ho,hh,hh,fun _ => hf,fun hz => (hn hz).elim⟩,he⟩

theorem lift_shallow (hl : Shallow m y) (hb : m ≤ b) (hn : b ≠ z)
    (ho : isOT (psi (idx 0) (app b (node 0 y)) z) = true)
    (hc : cof y = .big z) (ht : Normal.Tail z y) (hv : isOT (node 0 v) = true)
    (hh : Ramp.Close (idx 0) y v) (hu : v ≤ fs y one) :
    cof (app b (node 0 y)) = .big z ∧ Normal.Tail z (app b (node 0 y)) ∧
    isOT (psi (idx 0) (app b (node 0 v)) z) = true ∧
    Ramp.Close (idx 0) (app b (node 0 y)) (app b (node 0 v)) ∧
    app b (node 0 v) ≤ fs (app b (node 0 y)) one := by
  have hy : y ≠ z := by intro he;rw [he] at hc;contradiction
  obtain ⟨hframe,he⟩ := upper_frame hl hb hn ho
  have hf : Ramp.Edge (idx 0) b b 0 y := .inl ⟨fun e => (hn e).elim,.inl hframe⟩
  obtain ⟨hf',hl'⟩ := hf.close (isOT_natT 1) hv hh
  have hu' := hf.bound hc (Hole.idx_pos _) ht hv hu
  have he' : feed (idx 0) b 0 v = app b (node 0 v) :=
    by
      rcases hf'.view with h|⟨_,hbad,_⟩
      · exact h.append (.inl hn)
      exact (lt_irrefl _ hbad).elim
  have hto := hf'.parent
  have htt := hf.tail ht hy (not_succ_of_cof_big hc)
  rw [he'] at hto
  rw [he] at htt
  rw [he,he'] at hl' hu'
  exact ⟨by rw [cof_app _ (by simp [node])];exact cof_psi_pass hy hc (Hole.idx_pos 0),
    htt,hto,hl',hu'⟩

structure Drop (m y v : T) : Prop where
  small : Shallow m y
  cof : Ytosk.cof y = .big z
  tail : Normal.Tail z y
  ot : isOT (node 0 v) = true
  close : Ramp.Close (idx 0) y v
  bound : v ≤ fs y one

variable {F : T → T}

theorem Chain.inner (h : Chain F m l) (ho : isOT (F x) = true) : isOT x = true := by
  induction h generalizing x with
  | root _ => exact ho
  | child _ _ _ _ ih => exact isOT_app_right (isOT_arg (ih ho))

theorem carry (h : Chain F m l) (hm : Inlay.stop ≤ m) (hd : Drop m y v) (ho : isOT (F (node 0 y)) = true) :
    ∃ u w, F (node 0 y) = node 0 u ∧ F (node 0 v) = node 0 w ∧ Drop l u w := by
  induction h generalizing y v with
  | root h =>
    refine ⟨_,_,rfl,rfl,⟨?_,hd.cof,hd.tail,hd.ot,hd.close,hd.bound⟩⟩
    rcases hd.small with hy|⟨p,u,hp,hg,he,hu⟩
    · exact .inl (hy.trans h)
    exact .inr ⟨p,u,hp.trans h,hg,he,hu⟩
  | @child F p w m l h hp hg hw ih =>
    obtain ⟨hc,ht,hot,hl,hb⟩ := lift_shallow hd.small (le_app_self p w)
      (((show z < Inlay.stop by decide).trans_le hm).trans_le (le_app_self _ _)).ne'
      (h.inner ho) hd.cof hd.tail hd.ot hd.close hd.bound
    have hs : Shallow m (app (app p w) (node 0 y)) :=
      .inr ⟨p,app w (node 0 y),hp,hg,app_assoc _ _ _,(hw.append (low_node _)).resolve_left
        (fun e => (show node 0 y ≠ z by simp [node]) (app_eq_z e).2)⟩
    exact ih (hm.trans hp) ⟨hs,hc,ht,hot,hl,hb⟩ ho

theorem seed (hf : a'.mem c) (hb : Inlay.arg ≤ b) (h : Branch g 0 (idx 0) (d+1) A e y)
    (hlo : y ≤ Inlay.stop) (ho : isOT (c.val b (node 0 y)) = true) :
    ∃ v, Body g (idx 0) (d+1) A v ∧ v < y ∧ isOT (c.val b (node 0 v)) = true ∧
      cof (c.arg b (node 0 y)) = .big z ∧
      SeedOK z (c.arg b (node 0 y)) z (c.val b (node 0 v)) := by
  obtain ⟨_,v,hr,hv,hh,hu⟩ := h.drop (isOT_natT _)
  have H := a'.strong hf
  have hd : Drop a'.bound y v := ⟨.inl (hlo.trans a'.large),h.data.2.1,h.data.2.2,hv,hh,hu⟩
  obtain ⟨u,w,heY,heV,hd'⟩ := carry (a'.chain hf) a'.large hd
    (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho))))
  refine ⟨v,hr.body,hh.soft.1,?_⟩
  unfold Scope.val at ho ⊢
  unfold Scope.arg
  rw [heY] at ho ⊢
  rw [heV]
  obtain ⟨hc,ht,hot,hl,hb'⟩ := lift_shallow hd'.small le_rfl ((show z < Inlay.stop by decide).trans_le H.1).ne'
    (isOT_app_right (isOT_arg ho)) hd'.cof hd'.tail hd'.ot hd'.close hd'.bound
  obtain ⟨hx,_,hv',hh',hu'⟩ := lift_drop (a:=z) rfl ((H.2 (node 0 u)).le.trans hb)
    ((show z < Inlay.arg by decide).trans_le hb).ne' ho hc ht hot hl hb'
  exact ⟨hv',hx,hh'.soft.seed ho hx le_rfl hv' hu'⟩

#print axioms parent
#print axioms seed
end Ytosk.Inverse.Vault

