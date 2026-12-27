import Inverse.VaultSeed

/-! # Solving the diagonal at index zero by lifting the dropped term -/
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

theorem through (c : Scope d) (b : T) (hc : cof y = .big z) (x : T) :
    fs (c.arg b (node 0 y)) x = c.arg b (node 0 (fs y x)) := by
  have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
  have he : node 0 y ≠ z := by simp [node]
  obtain ⟨hbig,hfs⟩ := c.big he (cof_psi_pass hn hc (Hole.idx_pos 0)) x
  have ht : cof (c.f.term (c.F (node 0 y))) = .big z := by
    rw [Front.term,cof_app _ (c.pos he),hbig]
  have hu : c.f.term (c.F (node 0 y)) ≠ z := by intro e;rw [e] at ht;contradiction
  rw [Scope.arg,Front.arg,fs_app _ (by simp [Low.part]),Low.part,show one = idx 0 from rfl,
    fs_psi_pass hu ht (Hole.idx_pos 0),Front.term,fs_app _ (c.pos he),hfs,node,
    fs_psi_pass hn hc (Hole.idx_pos 0)];rfl

theorem branch (hf : a'.mem c) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (c.val b (node 0 y))) (ih : Below a' g y)
    (hlo : y ≤ Inlay.stop) (h : Branch g 0 (idx 0) (d+1) A e y)
    (hd : D.1 = c.leftM P ++ block 0 d (A ++ [(e,1,0)])) :
    Scheme.Solved P (Known P) D (c.val b (node 0 y)) := by
  let B := c.leftM P ++ [(d,1,0)]
  have he : D.1 = cap (B ++ A) e := by simpa [B,block,cap] using hd
  have hl : par (cap (B ++ A) e) 1 (B++A).length = some 0 := by
    have hh : B ++ A = c.leftM P ++ block 0 d A := by simp [B,block]
    rw [hh] at he ⊢
    exact parent h (c.loc s.seed.atomic) (he ▸ D.2)
  obtain ⟨v,hv,hlt,ho,hc,hs⟩ := seed hf hb h hlo hr.ot
  have hh : Known P (B ++ A) (c.val b (node 0 v)) := by
    unfold B
    rw [List.append_assoc,List.singleton_append]
    exact (ih hv (Spire.inner_ot c (b:=b) (x:=node 0 v) ho) hlt).known hf s hb ho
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
  exact (ih hw hu hg).known hf s hb hot

#print axioms branch
end Ytosk.Inverse.Vault

