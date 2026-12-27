import Inverse.IndexPlain

/-! # Nonuniform add units for the subscript of Omega -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

def headPair (j : Nat) : Mat := [(j*2,j,0),(1+j*2,j+1,1)]
def block (j : Nat) (L : List (Mat × T)) : Mat :=
  headPair j ++ band (2+j*2) (j+1) L

theorem block_len (j : Nat) (L : List (Mat × T)) : (block j L).length = Layers.size 0 L := by
  simp only [block,List.length_append,band_length,Layers.size];rfl

theorem band_min (hi : i < (band d j L).length) : d ≤ entry (band d j L) 0 i := by
  have hm : col (band d j L) i ∈ band d j L := by
    simp [col,List.getD_eq_getElem?_getD,hi]
  obtain ⟨r,_,hh⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp hh with hh|hh
  · rw [e0_of_col hh]
  obtain ⟨⟨x,y,z'⟩,_,hh⟩ := List.mem_map.mp hh
  rw [e0_of_col hh.symm];simp;omega

theorem shape_block (h : N = [] ∨ Shape N ((j+1)*2) (j+1)) :
    Shape (block j L ++ N) (j*2) j := by
  refine ⟨by simp [block,headPair],rfl,⟨1,?_⟩,?_⟩
  · change (_,_,_) = _
    rw [Nat.add_comm 1]
  intro t ht hi
  rw [List.length_append] at hi
  by_cases hl : t < (block j L).length
  · rw [← entry_take _ _ hl,List.take_left]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show (headPair j).length ≤ t from ht)
    rw [block,Blocks.ent_right]
    rw [block,List.length_append] at hl
    have := band_min (Nat.lt_of_add_lt_add_left hl)
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
  rw [Blocks.ent_right]
  rcases h with rfl|h
  · simp at hi
  cases t with
  | zero => rw [e0_of_col h.root];omega
  | succ t => exact lt_trans (by omega) (h.later (Nat.succ_pos t) (by omega))

theorem layer (he : M = (P ++ block j L) ++ N)
    (h : N = [] ∨ Shape N ((j+1)*2) (j+1) ∨ N = [((j+1)*2,j+1,0)]) (ht : Sound L) (hc : Cons M ρ) :
    Layer M 0 P.length j L ρ := by
  have hl : M.length = P.length + Layers.size 0 L + N.length := by simp [he,block_len,Nat.add_assoc]
  have hg : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hh (t : Nat) : col M (P.length + Layers.size 0 L + t) = col N t := by
    rw [he,← hg,Blocks.col_right]
  have hed (hi : P.length + Layers.size 0 L < M.length) :
      col M (P.length + Layers.size 0 L) = (2+j*2,j+1,0) := by
    rw [show col M (P.length + Layers.size 0 L) = col N 0 from hh 0]
    rcases h with rfl|h|rfl
    · simp at hl;omega
    · rw [h.root];congr 1;omega
    rw [Nat.add_comm 2, Nat.add_mul,Nat.one_mul];rfl
  refine ⟨by omega,?_,?_,?_,hed,?_⟩
  · rw [he,List.append_assoc];exact Blocks.col_right _ _ 0
  · intro q hp hq
    have : q = 1 := by unfold span at hq;omega
    rw [this,he,List.append_assoc,Blocks.col_right];rfl
  · have he' : (P ++ headPair j).length = P.length + span 0 := by rw [List.length_append];rfl
    rw [← he']
    apply band_view _ _ _ ht hc
    · rw [show (P ++ headPair j).length + (pieces L).length = (P ++ block j L).length by
        rw [hg,he',Layers.size,Nat.add_assoc],he,List.take_left,block,List.append_assoc]
    · rw [he',Nat.add_assoc];exact Nat.le.intro hl.symm
    · rw [he',Nat.add_assoc];exact fun hi => e0_of_col (hed hi)
  intro t hlo hhi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
  rcases h with rfl|h|rfl
  · simp at hl;omega
  · rw [he,← hg,Blocks.ent_right,show 2+j*2 = (j+1)*2 by omega]
    exact h.later (by omega) (by omega)
  simp at hl;omega


theorem unit_gt (hd : Placed 0 L) (a : T) : a < add a (unit L) := by
  obtain ⟨x,y,e⟩ := (single hd).2
  rw [e];exact lt_add_principal _ _ _

theorem alone (hd : Placed 0 L) (j : Nat) (a : T) :
    Reads (block j L) (j*2) j a (add a (unit L)) := by
  refine ⟨by simpa using (shape_block (j := j) (L := L) (N := []) (.inl rfl)),
    unit_gt hd a,?_⟩
  intro P M ρ he hc hv ha hs
  have hh := layer (N := []) (j := j) (P := P) (L := L) (by simpa using he) (.inl rfl) hd.1 hc
  exact finish hh hc hv ha hd (by simp [he,block_len]) hs

theorem Reads.block_cons (h : Reads N ((j+1)*2) (j+1) (add a (unit L)) s) (hd : Placed 0 L) :
    Reads (block j L ++ N) (j*2) j a s := by
  refine ⟨shape_block (.inr h.toShape),lt_trans (unit_gt hd a) h.lt,?_⟩
  intro P M ρ he hc hv ha hs
  rw [← List.append_assoc] at he
  have hh := layer he (.inr (.inl h.toShape)) hd.1 hc
  have hl : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
  have hi : P.length + Layers.size 0 L+1 < M.length := by
    rw [he,List.length_append,hl];exact Nat.add_lt_add_left h.len _
  have ht := edge_value hh hc hv ha hd hi (by rw [← hl,he,Blocks.col_right,Nat.add_comm 1];exact h.next)
  have hv' := h.value he hc (by rw [hl,ht]) (isOT_add ha (single hd).1) hs
  rw [hl] at hv'
  exact prepend hh hc hv ha hd (by omega) hs h.lt (unit_gt hd a).le hv'

#print axioms Reads.block_cons
end Ytosk.Inverse.Index
