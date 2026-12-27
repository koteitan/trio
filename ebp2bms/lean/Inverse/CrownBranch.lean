import Inverse.CrownActive

/-! # The diagonal at index zero. Carry the first term through the fixed prefix. -/
namespace Ytosk.Inverse.Crown
open T Forest Graft Levels Normal
open Groups (liftBy)
open Stack (Tree Roots)
open Principal (standard)
open Inlay.Sub (Front initial)
open Inlay.Sub.Front (Supports Covered)
open Spire (Prefix)
variable {d r e k n : Nat} {a x y v b w u t : T} {A B C L R M N P Q : Mat} {D : trio.State}
variable {f : Front}

theorem seed (hf : Large f) (hb : Inlay.arg ≤ b) (h : Branch 0 (idx 0) 3 A e y)
    (ho : isOT (f.val b (node 0 y)) = true) :
    ∃ v, Body (idx 0) 3 A v ∧ v < y ∧ isOT (f.val b (node 0 v)) = true ∧
      cof (f.arg b (node 0 y)) = .big z ∧
      SeedOK z (f.arg b (node 0 y)) z (f.val b (node 0 v)) := by
  obtain ⟨_,v,hr,hv,hh,hs,hu⟩ := h.drop (isOT_natT _)
  have hd : Badge.Drop y v := ⟨h.data.2.1,h.data.2.2,.inl h.small,hv,hh,hs,hu⟩
  obtain ⟨hc,ht,hot,hl,hsh,hb'⟩ :=
    hd.up (isOT_natT 1) hf.1 (isOT_app_right (isOT_arg ho))
  have hn : app f.stop (node 0 y) ≠ z := by intro he;rw [he] at hc;contradiction
  have hlt : app f.stop (node 0 y) < b := (hf.2 _).trans_le hb
  obtain ⟨hg,he⟩ := root_frame (r:=0) hlt ho
  obtain ⟨hg',hl',_⟩ := hg.drop rfl hot hl hsh
  have huv := hg.bound hn hc (Hole.idx_pos 0) ht hot hb'
  have he' := hg'.append (.inl ((z_le _).trans_lt hlt).ne')
  have hv' := hg'.parent
  rw [he'] at hv'
  rw [he,he'] at hl' huv
  have hx : cof (f.arg b (node 0 y)) = .big z := by
    rw [Front.arg,cof_app _ (by simp [Low.part])]
    exact cof_psi_pass hn hc (Hole.idx_pos 0)
  exact ⟨v,hr.body,hh.1,hv',hx,seedOK_of_lhd ho hx (lt_irrefl' _) hv' huv hl'⟩

theorem through (f : Front) (b : T) (hc : cof y = .big z) (x : T) :
    fs (f.arg b (node 0 y)) x = f.arg b (node 0 (fs y x)) := by
  have hn : y ≠ z := by intro he;rw [he] at hc;contradiction
  have ht : cof (f.term (node 0 y)) = .big z := by
    rw [Front.term,cof_app _ (by simp [node])]
    exact cof_psi_pass hn hc (Hole.idx_pos 0)
  have hu : f.term (node 0 y) ≠ z := by intro he;rw [he] at ht;contradiction
  rw [Front.arg,fs_app _ (by simp [Low.part]),Low.part,show one = idx 0 from rfl,fs_psi_pass hu ht (Hole.idx_pos 0),
    Front.term,fs_app _ (by simp [node]),node,fs_psi_pass hn hc (Hole.idx_pos 0)];rfl

theorem branch (hf : Large f) (s : After.Base P b) (hb : Inlay.arg ≤ b)
    (hr : Roots D.1 (f.val b (node 0 y))) (ih : Below y)
    (h : Branch 0 (idx 0) 3 A e y)
    (hd : D.1 = P ++ f.fixed ++ block 0 2 (A ++ [(e,1,0)])) :
    Scheme.Solved P (Known P) D (f.val b (node 0 y)) := by
  let B := P ++ f.fixed ++ [(2,1,0)]
  have he : D.1 = cap (B ++ A) e := by simpa [B,block,cap] using hd
  have hl : Badge.Located (B ++ A) e := by
    apply Badge.locate_branch h
    intro L x hx
    unfold B
    rw [List.append_assoc,List.singleton_append]
    exact Badge.Located.child (r:=0) (f.located s.seed.atomic) (Badge.layout hx.word).lower
  obtain ⟨v,hv,hlt,ho,hc,hs⟩ := seed hf hb h hr.ot
  have hh : Known P (B ++ A) (f.val b (node 0 v)) := by
    unfold B
    rw [List.append_assoc,List.singleton_append]
    exact (ih hv (isOT_app_right (isOT_arg (isOT_app_right (isOT_arg ho)))) hlt).known hf s hb ho
  have hn : D.1 ≠ [] := by rw [he];simp [cap]
  suffices Tree D.1 (f.val b (node 0 y)) ∧ ∀ i,
      Known P (expand D.1 (i+1)) (evaluate (expand D.1 (i+1))) from
    Scheme.cap_solved hn this.1 this.2
  refine Scheme.cap_tree he hl hc hr hs hh ?_ known_ind
  intro j ht
  let t := gamS z (f.arg b (node 0 y)) (f.val b (node 0 v)) j
  have hot := isOT_diag_seed hr.ot hc (lt_irrefl' _) hs j
  change isOT (psi z (fs (f.arg b (node 0 y)) t) z) = true at hot
  rw [through f b h.data.2.1] at hot
  have hu : isOT (node 0 (fs y t)) = true :=
    isOT_app_right (isOT_arg (isOT_app_right (isOT_arg hot)))
  have ht' : t ≠ z := by cases j <;> simp [t,gamS,Front.val,Low.val]
  have hw := h.fill_zero ht ht' hu
  have hv' : Valid y t := ⟨ht.data.2.2.ot,by rw [h.data.2.1];exact val_lt_Om1 (Tower.val ht)⟩
  have hg := (fs_ot_lt (isOT_arg h.data.1) hv').2
  rw [gamS]
  change Known P _ (psi z (fs (f.arg b (node 0 y)) t) z)
  rw [through f b h.data.2.1]
  unfold B
  rw [List.append_assoc,List.append_assoc (P ++ f.fixed),List.singleton_append]
  exact (ih hw hu hg).known hf s hb hot

#print axioms seed
#print axioms branch
end Ytosk.Inverse.Crown

