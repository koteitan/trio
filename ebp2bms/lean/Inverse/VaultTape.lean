import Inverse.VaultTags

/-! # Exact contribution of each independent group to the argument at the root -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

theorem lengths (he : N = P ++ tile L ++ tape X) :
    P.length < (P ++ tile L).length ∧ (P ++ tile L).length ≤ N.length ∧
    (P ++ tile L).length = P.length+1+(pieces L).length := by
  simp [he,tile_eq];omega

theorem single (he : N = P ++ tile L ++ tape X) (hd : Placed 0 L) (hc : Cons N ρ)
    (ha : Clear N) (hp : 0 < P.length) :
    cnt N ρ 0 P.length = Om (unit L) := by
  obtain ⟨h₁,h₂,h₃⟩ := lengths he
  have hl := h₁.trans_le h₂
  have hq : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ tape X) 0
  have hpar := (ha.parent hp hl hq).2
  have hv := view he hd hc
  have hs : (P++tile L).length < N.length → entry N 0 (P++tile L).length < 2 := by
    intro h
    rw [he]
    have ht : entry (P ++ tile L ++ tape X) 0 (P ++ tile L).length = entry (tape X) 0 0 :=
      Blocks.ent_right _ _ 0 0
    rw [ht,first X (by simp [he] at h;exact List.length_pos_iff.mp h)]
    decide
  have ht : Index.Tag N 0 P.length 0 L ρ [] := by
    refine ⟨hl,hq,hpar,hv,?_,.inl rfl⟩
    exact Index.tag_kids (j:=0) hv hq h₃ le_rfl h₂ hs
      (fun h => (lt_irrefl _ h).elim) (by intros;omega) |>.trans (by simp)
  have hb : ρ.v 0 = z := by
    rw [(hc _ (hp.trans hl)).2,vRhs,e1_of_col ha.root,if_pos rfl]
  have hh : ρ.v P.length = unit L := by
    rw [ht.subscript hc hb rfl hd,add_z_left]
  have hz : col N P.length ≠ bump N 0 := by rw [hq,bump,e1_of_col ha.root];simp
  rw [cnt,if_neg hz,if_neg (fun h => ha.no_upgrade hpar h.1),(hc _ hl).1,oRhs,hh,ht.kids,
    List.map_append,Layers.zero_prefix ht.zeros]
  exact sf_ot (isOT_om.mpr (Layers.single hd).1)

theorem roots (he : N = P ++ tile L ++ tape X) (hd : Placed 0 L) (hc : Cons N ρ)
    (ha : Clear N) (hp : 0 < P.length) :
    list N 0 P.length N.length = P.length :: list N 0 (P++tile L).length N.length := by
  obtain ⟨h₁,h₂,h₃⟩ := lengths he
  have hl := h₁.trans_le h₂
  have hq : col N P.length = (1,1,1) := by
    rw [he,List.append_assoc];exact Blocks.col_right P (tile L ++ tape X) 0
  have hpar := (ha.parent hp hl hq).1
  apply eq_of_sorted_mem _ _ (sorted ..)
  · rw [List.pairwise_cons]
    exact ⟨fun i hi => h₁.trans_le (mem.mp hi).2.1,sorted ..⟩
  intro i
  rw [mem,List.mem_cons,mem]
  constructor
  · rintro ⟨⟨hi,ht⟩,hx,_⟩
    rcases hx.eq_or_lt with rfl|hx
    · exact .inl rfl
    refine .inr ⟨⟨hi,ht⟩,?_,hi⟩
    by_contra! hg
    have hu := (view he hd hc).past i hx (hg.trans_eq h₃)
    have hh := ((par0_spec _).mp ht).2.2 _ hp hx
    rw [e0_of_col hq] at hh;omega
  rintro (rfl|⟨h,hh,hi⟩)
  · exact ⟨⟨hl,hpar⟩,le_rfl,hl⟩
  exact ⟨h,h₁.le.trans hh,hi⟩

theorem read (he : N = P ++ tape X) (hd : Valid X) (hc : Cons N ρ) (ha : Clear N)
    (hp : 0 < P.length) :
    (list N 0 P.length N.length).map (cnt N ρ 0) = X.map (fun L => Om (unit L)) := by
  induction X generalizing P with
  | nil =>
    have h : N.length = P.length := by rw [he];simp [tape]
    have hh : list N 0 P.length N.length = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (by intro i hi;have := (mem.mp hi).2;omega)
    rw [hh];rfl
  | cons L X ih =>
    rw [cons,← List.append_assoc] at he
    have h := hd L (by simp)
    rw [roots he h hc ha hp,List.map_cons,single he h hc ha hp,
      ih he (fun L h => hd L (by simp [h])) (hp.trans (lengths he).1)]
    rfl

theorem argument (hd : Valid X) (hs : standard (line X)) :
    Snoc.arg (line X) = sumN (X.map (fun L => Om (unit L))) := by
  have hc := consistent hs.1 hs.2
  have hh := read (P:=[(0,0,0)]) rfl hd hc (clean hd hc) (by decide)
  have he : list (line X) 0 1 (line X).length = children (line X) 0 := by
    rw [list,List.filter_eq_self]
    intro i hi
    obtain ⟨hi,hp⟩ := mem_children_iff.mp hi
    exact decide_eq_true ⟨par_lt _ _ _ _ hp,hi⟩
  rw [Snoc.arg,← he]
  exact congrArg sumN hh

theorem repeated (h : Placed 0 L) (hs : standard (line (List.replicate n L))) :
    Snoc.arg (line (List.replicate n L)) = mulT (Om (unit L)) n := by
  have hd : Valid (List.replicate n L) :=
    fun _ hm => (List.eq_of_mem_replicate hm).symm ▸ h
  rw [argument hd hs,List.map_replicate,← summands_mulT_eq (x:=Om (unit L)) ⟨_,_,rfl⟩]
  exact Mountain.total (isOT_mulT (isOT_om.mpr (Layers.single h).1) ⟨_,_,rfl⟩ _)

#print axioms argument
#print axioms repeated
end Tags
end Ytosk.Inverse.Vault
