import Inverse.VaultTape

/-! # Horizontal expansion after the last 211 group -/
namespace Ytosk.Inverse.Vault
namespace Tags
open T Forest Groups Layers
open Principal (standard)
open Woods (list mem sorted)
variable {M P N Q : Mat} {p i n j : Nat} {L K : Segment} {X Y : List Segment} {ρ : Valn}

open Levels
open Woods (same_copy)
open Markers (F)
def lastM (L : Segment) := [(0,0,0)] ++ tile L ++ [(2,0,0)]
def value (L : Segment) := psi z (psi (unit L) one z) z

theorem repeat_mark {d r : Nat} {L : Mat} (A : Mat) (hw : Badge.Floor (d+1) L) (n : Nat) :
    expand (A ++ (d,r+1,1)::L ++ [(d+1,0,0)]) n =
      A ++ (List.range n).flatMap (fun _ => (d,r+1,1)::L) := by
  let R := A ++ (d,r+1,1)::L
  let N := R ++ [(d+1,0,0)]
  have hl : R.length = A.length+1+L.length := by simp [R]; omega
  have hh : N.length = R.length+1 := by simp [N]
  have hu : N.length-1 = R.length := by omega
  have hc : col N R.length = (d+1,0,0) := Blocks.col_right R [(d+1,0,0)] 0
  have ht : TRIO.srow N (N.length-1) = 0 := by
    unfold TRIO.srow; rw [hu,← entry_eq,← entry_eq,e1_of_col hc,e2_of_col hc]; rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,hu,par0_spec,e0_of_col hc]
    refine ⟨by omega,?_,?_⟩
    · rw [← entry_take _ _ (by omega : A.length < R.length),show N.take R.length = R from List.take_left]
      have hv : col R A.length = (d,r+1,1) := Blocks.col_right _ ((d,r+1,1)::L) 0
      rw [e0_of_col hv]; omega
    intro i hi hi'
    rw [← entry_take _ _ hi',show N.take R.length = R from List.take_left]
    have he : R = (A ++ [(d,r+1,1)]) ++ L := by simp [R]
    rw [he] at hi' ⊢
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show (A ++ [(d,r+1,1)]).length ≤ i by simp;omega)
    simp only [List.length_append] at hi'
    rw [← show ix (A++[(d,r+1,1)]) k = ((A++[(d,r+1,1)]) : Mat).length+k from rfl,ex0 (by omega : k < L.length)]
    exact hw (by omega)
  have hz : ¬ (TRIO.entry N 0 (N.length-1) = 0 ∧ TRIO.entry N 1 (N.length-1) = 0 ∧
      TRIO.entry N 2 (N.length-1) = 0) := by rw [hu,← entry_eq,e0_of_col hc]; simp
  have ht' : N.take A.length = A := by simp [N,R,List.append_assoc]
  have hh' : N.length-1-A.length = ((d,r+1,1)::L).length := by rw [List.length_cons]; omega
  change expand N n = _
  rw [expand_eq_gexp N n (by omega) hz hp,ht,if_neg (by decide),if_neg (by decide),
    TRIO.gexp,ht',hh',TRIO.gcopies]
  have hd (j : Nat) : TRIO.gcopy N A.length ((d,r+1,1)::L).length 0 0 j = (d,r+1,1)::L :=
    same_copy A _ _ j
  simp only [hd]


theorem floor (h : Placed 0 L) (hs : standard (lastM L)) : Badge.Floor 2 (pieces L) := by
  have hv := Index.band_after (P:=[(0,0,0)]) (Q:=[(2,0,0)]) (j:=0) (L:=L) rfl h.1
    (consistent hs.1 hs.2) (fun _ => rfl)
  intro i hi
  have hh := hv.past (2+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi 2)
  have hl : 2+i < ([(0,0,0)] ++ tile L).length := by simp [tile_eq];omega
  change 2 ≤ entry (lastM L) 0 (2+i) at hh
  rw [← entry_take _ _ hl,lastM,List.take_left] at hh
  exact (show 2 ≤ entry ([(0,0,0),(1,1,1)] ++ pieces L) 0 (2+i) from hh).trans_eq
    (Blocks.ent_right [(0,0,0),(1,1,1)] _ 0 i)

theorem expansion (h : Placed 0 L) (hs : standard (lastM L)) (n : Nat) :
    expand (lastM L) n = line (List.replicate n L) := by
  rw [lastM,tile_eq,repeat_mark (d:=1) (r:=0) _ (floor h hs),line,tape]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.replicate_succ',List.flatMap_append,ih]
    rfl

theorem valid (h : Placed 0 L) : isOT (value L) = true := by
  have hd : Continuity.Seed 0 (unit L) := h.arg_small.1.outer h.arg_small.2
  have hl : z < unit L := (z_lt_psi _ _ _).trans hd.pos
  have ht : isOT (psi (unit L) one z) = true := by
    refine isOT_psi_iff.mpr ⟨hd.single.1,rfl,rfl,z_le _,?_⟩
    simp [one,comps,show lt z (unit L) = true from hl]
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  have hb : Om (unit L) < psi (unit L) one z :=
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,by decide⟩)
  have hh : ∀ q ∈ comps z (Om (unit L)), q < Om (unit L) := comps_lt hd.outer
  simp [Om,one,comps] at hq hh
  rcases hq with ⟨h₀,rfl|⟨_,rfl⟩|h₁⟩
  · exact (psi_lt_psi_z_iff.mpr (.inl hl) : one < Om (unit L)).trans hb
  · exact z_lt_psi _ _ _
  exact (hh q h₀ (.inr h₁)).trans hb

theorem sequence (L : Segment) (n : Nat) :
    cof (value L) = .omega ∧ fs (value L) (natT n) = psi z (mulT (Om (unit L)) n) z := by
  have hh := Normal.omega_psi z (cof_succ_arg (unit L) z) n
  rw [fs_succ_arg] at hh
  exact hh

theorem step_eval (h : Placed 0 L) (hs : standard (lastM L)) (n : Nat) :
    evaluate (expand (lastM L) n) = fs (value L) (natT n) := by
  have ht : standard (expand (lastM L) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  rw [expansion h hs] at ht ⊢
  have ho := (Normal.omega_ot (valid h) (sequence L n).1 n).1
  rw [(sequence L n).2] at ho ⊢
  have hd : Valid (List.replicate n L) := fun _ hm => (List.eq_of_mem_replicate hm).symm ▸ h
  have ha := (clean hd (consistent ht.1 ht.2)).atomic (by simp [line])
  rw [Weak.eval_atomic ha ht.1 ht.2,repeated h ht,← sp_eq_spArg,sp_fold _ z ho];rfl

#print axioms step_eval
end Tags
end Ytosk.Inverse.Vault
