import Inverse.VaultRoom

/-! # Closing normalized children by descent on their argument -/
namespace Ytosk.Inverse.Vault
open T Forest Graft Levels
open Arbor
open Normal (block many omega_ot omega_psi small_app small_node)
variable {g : T}
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
open Crown (Known known_ind)
open Spire (Scope)
variable {c : Scope d} {a' : Tier d}

variable {S : Nat → Mat}
variable {U : Nat → Mat}

open Groups (lift_shift)

set_option maxHeartbeats 3500000
namespace Pocket
open Entry (under around join)
variable {V : Nat → Mat}

variable {W : Room}

theorem Room.down (h : W.mem c (node 0 y)) (hl : v < y) : W.mem c (node 0 v) :=
  W.lower h (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)).le

theorem sequence (hf : W.mem c x) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b x)) (hn : D.1 ≠ []) (h : SuccPath x)
    (kids : ∀ n, ∃ j N, n < j ∧ expand D.1 (n+2) = c.leftM P ++ N ∧
      Holds W d N (fs x (natT j))) : Scheme.Solved P (Known P) D (c.val b x) := by
  have hh := (c.lim b h.ne_z' h.cof 0).1
  apply Scheme.solved_seq hn hr hh _ known_ind
  intro n
  obtain ⟨j,N,hj,he,hw⟩ := kids n
  have ho := omega_ot hr.ot hh j
  refine ⟨_,?_,ho.1,(Nested.increasing hh hj).le,ho.2⟩
  rw [he,(c.lim b h.ne_z' h.cof j).2]
  apply hw.known (W.lower hf (omega_ot (Spire.inner_ot c (b:=b) (x:=x) hr.ot) h.cof j).2.le) s hb
  rw [← (c.lim b h.ne_z' h.cof j).2]
  exact ho.1

theorem sequence3 (hf : W.mem c x) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b x)) (hn : D.1 ≠ []) (h : SuccPath x)
    (kids : ∀ n, ∃ j N, n < j ∧ expand D.1 (n+3) = c.leftM P ++ N ∧
      Holds W d N (fs x (natT j))) : Scheme.Solved P (Known P) D (c.val b x) := by
  have hh := (c.lim b h.ne_z' h.cof 0).1
  apply Fan.solved_seq hn hr hh _ known_ind
  intro n
  obtain ⟨j,N,hj,he,hw⟩ := kids n
  have ho := omega_ot hr.ot hh j
  refine ⟨_,?_,ho.1,(Nested.increasing hh hj).le,ho.2⟩
  rw [he,(c.lim b h.ne_z' h.cof j).2]
  apply hw.known (W.lower hf (omega_ot (Spire.inner_ot c (b:=b) (x:=x) hr.ot) h.cof j).2.le) s hb
  rw [← (c.lim b h.ne_z' h.cof j).2]
  exact ho.1

theorem moving (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (hc : Changing g (idx 0) (d+1) A e x y) (ht : Tree M x) (hm : M ≠ [])
    (hz : col M (M.length-1) ≠ (0,0,0))
    (hd : D.1 = c.leftM P ++ block 0 d (A ++ liftBy e M)) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hl := omega_psi one hc.limit
  have hv := c.lim b (x:=node 0 y) (by simp [node]) (hl 0).1
  have he (N : Mat) : c.leftM P ++ block 0 d (A ++ liftBy e N) =
      c.leftM P ++ block 0 d A ++ liftBy e N := by simp [block]
  refine Fan.moving_solved ⟨hc.pos,(hv 0).1,?_⟩ ht hm hz (hd.trans (he M)) hr known_ind
  intro n N hn
  have hot := (omega_ot hr.ot (hv 0).1 (n+2)).1
  have hg : fs (node 0 y) (natT (n+2)) = node 0 (fs y (natT (n+2))) := (hl _).2
  rw [(hv _).2,hg] at hot ⊢
  rw [← he]
  have hu := Spire.inner_ot c hot
  have hy := isOT_arg (Spire.inner_ot c (b:=b) (x:=node 0 y) hr.ot)
  have hlo := (omega_ot hy hc.limit (n+2)).2
  exact (ih hu hlo (hc.move n hn)).known (W.down hf hlo) s hb hot

theorem active (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (h : Active g 0 d M y) (hd' : D.1 = c.leftM P ++ M) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  obtain ⟨hg,k,i,e,A,t,v,u,hs,hl,hd,_,hu⟩ := h
  obtain ⟨hy,hns,_⟩ := Normal.diag_arg hd
  have hseed := hs.seed hl (hd.ot_node hg.ot)
  have hw := (W.diagonal hf hd b z).1
  apply Fan.solved_seq (by obtain ⟨_,_,he,_⟩ := hg;rw [hd',he];simp) hr hw.cof_omega _ known_ind
  intro n
  obtain ⟨j,hj,R,hR,he⟩ := hu n
  have hlo := hw.fs_le_fsD (Interval.gam_lower hd.node.2 (node k v) (Nat.le_of_succ_le hj))
  obtain ⟨ho',hhi⟩ := fsD_seed hseed hw hr.ot j
  have he' : fsD (c.val b (node 0 y)) (gamS (idx k) t (node k v) j) =
      c.val b (node 0 (fsD y (Normal.index k t v j))) := by
    rw [(W.diagonal hf hd b _).2,node,fsD_psi hy hns];rfl
  rw [he'] at hlo ho' hhi
  have hh := (fsD_seed hseed hd hg.ot j).2.1
  rw [node,fsD_psi hy hns] at hh
  have hv := ((psi_lt_psi_z_iff.mp hh).resolve_left (lt_irrefl _)).2
  rw [hd',he]
  refine ⟨_,?_,ho',hlo,hhi.1⟩
  obtain ⟨_,_,rfl,hg',hot⟩ := hR
  exact (ih hot hv hg'.body).known (W.down hf hv) s hb ho'

theorem tip (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (h : Tip g 0 d R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  obtain ⟨L,v,rfl,hv,he⟩ := h
  have hn : app v one ≠ z := fun e => (show one ≠ z by decide) (app_eq_z e).2
  have hx : SuccPath (node 0 (app v one)) := .base hn (isSucc_succ _)
  have ho := Spire.inner_ot c (b:=b) hr.ot
  have hu : Across W g v := ih (ot_prefix ho) (lt_succ_self _)
  apply sequence hf s hb hr (by rw [hd];simp [block]) hx
  intro n
  refine ⟨n+2,_,by omega,by rw [hd,he],?_⟩
  rw [node,fs_succ_arg]
  exact hu.many hv _

theorem repeat_seq (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (h : Repeating g (idx 0) (d+1) R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hp : SuccPath (node 0 y) := .arg h.1.ne_z' h.1.not_succ h.1
  have ho := Spire.inner_ot c (b:=b) hr.ot
  apply sequence3 hf s hb hr (by rw [hd];simp [block]) hp
  intro n
  obtain ⟨j,Q,hj,hq,_,he⟩ := h.2 n
  have hh := (omega_ot ho hp.cof j).1
  refine ⟨j,block 0 d Q,by omega,?_,?_⟩
  · rw [hd,block,← List.singleton_append,← List.append_assoc,he,List.append_assoc,
      List.singleton_append];rfl
  rw [node,(omega_psi _ h.1.cof _).2] at hh ⊢
  exact ih hh (omega_ot (isOT_arg ho) h.1.cof _).2 hq

theorem branch (ha : W.allows y) (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (h : Branch g 0 (idx 0) (d+1) A e y)
    (hd : D.1 = c.leftM P ++ block 0 d (A ++ [(e,1,0)])) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  let B := c.leftM P ++ [(d,1,0)]
  have he : D.1 = cap (B ++ A) e := by simpa [B,block,cap] using hd
  have hl : par (cap (B ++ A) e) 1 (B++A).length = some 0 := by
    have hh : B ++ A = c.leftM P ++ block 0 d A := by simp [B,block]
    rw [hh] at he ⊢
    exact parent h (c.loc s.seed.atomic) (he ▸ D.2)
  obtain ⟨_,v,hv,hov,hlt,hu⟩ := h.drop (isOT_natT _)
  obtain ⟨ho,hc,hs⟩ := W.seed hf ha hb ⟨h.data.2.1,h.data.2.2,hov,hlt,hu⟩ hr.ot
  have hh : Known P (B ++ A) (c.val b (node 0 v)) := by
    unfold B
    rw [List.append_assoc,List.singleton_append]
    exact (ih hov hlt.soft.1 hv.body).known (W.down hf hlt.soft.1) s hb ho
  have hn : D.1 ≠ [] := by rw [he];simp [cap]
  suffices Tree D.1 (c.val b (node 0 y)) ∧ ∀ i,
      Known P (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) from
    Scheme.cap_solved hn this.1 this.2
  refine Nested.cap_tree he hl hc hr hs hh ?_ known_ind
  intro j ht
  let t := gamS z (c.arg b (node 0 y)) (c.val b (node 0 v)) j
  have hot := isOT_diag_seed hr.ot hc (lt_irrefl' _) hs j
  change isOT (psi z (fs (c.arg b (node 0 y)) t) z) = true at hot
  rw [through c b h.data.2.1] at hot
  have hu : isOT (node 0 (fs y t)) = true :=
    Spire.inner_ot c (x:=node 0 (fs y t)) (b:=b) hot
  have ht' : t ≠ z := by cases j <;> simp [t,gamS,Scope.val,Front.val,Low.val]
  have hw := h.fill_zero ht ht' hu
  have hv' : Valid y t := ⟨ht.data.2.2.ot,by rw [h.data.2.1];exact val_lt_Om1 (Tower.val ht)⟩
  have hg := (fs_ot_lt (isOT_arg h.data.1) hv').2
  rw [gamS]
  change Known P _ (psi z (fs (c.arg b (node 0 y)) t) z)
  rw [through c b h.data.2.1]
  unfold B
  rw [List.append_assoc,List.append_assoc (c.leftM P),List.singleton_append]
  exact (ih hu hg hw).known (W.down hf hg) s hb hot

open BMRank (rank)
open Mountain (Between)

theorem span_solved (hf : W.mem c (node 0 y)) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below W g y)
    (h : Span d g R y) (hd : D.1 = c.leftM P ++ block 0 d R) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  have hn : D.1 ≠ [] := by rw [hd];simp [block]
  let t := c.val b (node 0 y)
  have hl := omega_psi one h.limit
  have hv := c.lim b (x:=node 0 y) (by simp [node]) (hl 0).1
  have hc : cof t = .omega := (hv 0).1
  have pick (n : Nat) : ∃ (E : trio.State) (j : Nat), n < j ∧ rank (trio.step D n) ≤ rank E ∧
      rank E < rank D ∧ Known P E.1 (fs t (natT j)) ∧ Tree E.1 (fs t (natT j)) := by
    obtain ⟨j,M,hj,ht,i,hi,he⟩ := h.move n
    obtain ⟨E,he',h₁,h₂⟩ := Between.state (R := c.leftM P ++ block 0 d M)
      (n := i) hn (by rw [hd];exact he _)
    have hh : Known P E.1 (fs t (natT j)) := by
      have ho := (omega_ot hr.ot hc j).1
      have hg : fs (node 0 y) (natT j) = node 0 (fs y (natT j)) := (hl _).2
      unfold t
      rw [(hv _).2,hg] at ho ⊢
      rw [he']
      have hu := Spire.inner_ot c (b:=b) (x:=node 0 (fs y _)) ho
      have hy := isOT_arg (Spire.inner_ot c (b:=b) (x:=node 0 y) hr.ot)
      exact (ih hu (omega_ot hy h.limit _).2 ht).known (W.down hf (omega_ot hy h.limit _).2) s hb ho
    exact ⟨E,j,hj,(BMRank.le (expansion_reach D hi)).trans h₁,h₂,hh,(hh E.2).1⟩
  apply Scheme.solved_of_cover _ hn
  · intro n
    obtain ⟨E,j,_,h₁,h₂,hg,ht⟩ := pick n
    exact ⟨E,h₁,h₂,_,hg,ht.data.2.2.ot⟩
  apply Woods.cofinal_tree hn hr
  · intro n
    obtain ⟨E,j,_,h₁,_,_,ht⟩ := pick n
    obtain ⟨B,k,hk,_,hh,_,hu⟩ := pick j
    exact ⟨B,h₁.trans_lt ((Woods.tree_lt ht hu).mpr (Nested.increasing hc hk)),hh,_,hu,
      (omega_ot hr.ot hc k).2⟩
  intro u hu hlu
  obtain ⟨n,hg⟩ := Normal.omega_above hr.ot hc hu hlu
  obtain ⟨E,j,hj,_,hh,_,ht⟩ := pick (n+1)
  exact ⟨E,hh,_,ht,hg.trans (Nested.increasing hc hj)⟩

#print axioms span_solved
#print axioms branch
#print axioms active
end Pocket
end Ytosk.Inverse.Vault

