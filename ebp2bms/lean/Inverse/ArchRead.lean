import Inverse.ArchBound

/-! # Reading a mixed prefix by the original column equations -/
namespace Ytosk.Inverse.Arch
open T Levels Forest 
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
open Weak.Upper (threshold)
open Grove.Peak (top)
open Fan (to_node mass_one sky_eq)
variable {a x y v b w u t μ η g : T} {r k d e i n s h : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}


open Grove.Peak (pair)
open March (Front Read)
open Deep (Place Slice Values Open floor)
open Mountain (Clear bare)
open Woods (list)
variable {m : Count} {ts : List T}

theorem many_next (M : Mat) (n : Nat) : many M (n+1) = M ++ many M n := by
  simp [many,List.range_succ_eq_map,List.flatMap_map]

theorem train_floor (h : Layout d L) (r : Nat) (m : Count) (S : Cargo) :
    Floor d (train d r m S ++ L) := by
  rw [train,chain,List.append_assoc,List.append_assoc]
  induction m.triples with
  | zero =>
    intro i;simpa only [Fan.train,List.append_assoc] using Fan.train_floor h r m.pairs S (i:=i)
  | succ n ih =>
    rw [many_next,List.append_assoc]
    rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    exact ih (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))

theorem prefix_front (hl : Floor (d+1) M) (hJ : Port.Start (d+1) r M)
    (hr : ∀ {D : Set Nat} {N : Mat} {i p : Nat} {ρ : Valn},
      Slice N D (d+1) i M → Place N D p (d+1) i → col N p = (d,r,0) → Open N p →
      Clear N p i → SInvX N → Cons N ρ → Values N ρ p →
      (list N p i (i+M.length)).map (cnt N ρ p) = ts ∧
      ∀ j k, i ≤ j → j < i+M.length → upg N j = some k → i ≤ k ∧ k < i+M.length) :
    Front d r (top r (d+1) ++ M) (threshold::ts) := by

  refine ⟨?_,by simp [top],rfl,?_⟩
  · rintro (_|_|_|j) hj
    · exact le_rfl
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    exact hl
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  intro D N i p ρ hw hp he hg hs hc hf
  change Slice N D (d+1) i ((d+1,r+1,1)::(pair d r ++ M)) at hw
  change ρ.v i = wT ∧ (list N p i (i+((d+1,r+1,1)::(pair d r ++ M)).length)).map _ = _ ∧
    ∀ j k, i ≤ j → j < i+((d+1,r+1,1)::(pair d r ++ M)).length → upg N j = some k →
      i ≤ k ∧ k < i+((d+1,r+1,1)::(pair d r ++ M)).length
  obtain ⟨hj,hm,hw'⟩ := Port.split_marker hw hJ
  obtain ⟨hwv,hx,hy,hz⟩ := Grove.Peak.value hm he hj hp hc hf hg
  have hp' : Place N D p (d+1) (i+1+(pair d r).length) := by
    apply hp.advance hm.size (by omega)
    intro j hj' hj''
    rcases hj'.eq_or_lt with rfl|hj'
    · exact (e0_of_col hj).symm.le
    exact Nat.le_of_lt (floor hm (Grove.Peak.lower d r) hj' hj'')
  have hprev : Clear N p (i+1+(pair d r).length) := by
    intro k hk
    change i+3 = k+1 at hk
    rw [← Nat.succ.inj hk]
    exact .inr hz
  obtain ⟨hu,hv⟩ := hr hw' hp' he hg hprev hs hc hf
  rw [Port.marker_list hw (Grove.Peak.lower _ _) hJ hs hp,List.map_cons,hu,hx]
  refine ⟨hwv,rfl,?_⟩
  intro j k hj' hh hu'
  rcases hj'.eq_or_lt with rfl|ht'
  · rw [upg,if_pos (.inr (.inl (e2_of_col hj)))] at hu';contradiction
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hy] at hu';cases hu';exact ⟨le_rfl,by simp [pair]⟩
  rcases (Nat.succ_le_of_lt ht').eq_or_lt with rfl|ht'
  · rw [hz] at hu';contradiction
  simp only [List.length_cons,List.length_append,pair,List.length_nil] at hh hv ⊢
  have := hv _ _ (by omega) (by omega) hu';omega


theorem prepend (ht : Front d r M ts) (n : Nat) :
    Front d r (many (top r (d+1)) n ++ M) (summands (mulT threshold n) ++ ts) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [many_next,List.append_assoc,mulT,summands_app,List.append_assoc]
    exact prefix_front ih.floor (fun _ => ⟨e0_of_col ih.head,.inr (e1_of_col ih.head)⟩)
      (fun hw hp he hg _ hs hc hf => (ih.read hw hp he hg hs hc hf).2)

theorem read_peak (h : Reading (d+1) L a)
    (ho : isOT (app (peak m r) a) = true) :
    Read d r (chain (d+1) r (inc m) ++ L) (app (peak m r) a) := by
  rw [chain,List.append_assoc]
  refine ⟨_,prepend (March.run h r m.pairs) m.triples,?_⟩
  have he := Mountain.total ho
  rw [peak,carry,amount,app_assoc,app_assoc,summands_app] at he
  rw [peak,carry,amount,app_assoc,app_assoc,March.carry,app_assoc];exact he

theorem read_mark (h : Reading (d+1) L a) (hs : Packet m r S) (hn : allowed m S)
    (ho : isOT (app (cost m S) a) = true) (hne : m.triples ≠ 0 ∨ m.pairs ≠ 0) :
    Read d (r+1) (train (d+1) (r+1) m S ++ L) (app (cost m S) a) := by
  rw [train,chain,List.append_assoc,List.append_assoc]
  have he := Mountain.total ho
  rw [cost,carry,amount,app_assoc,app_assoc,summands_app] at he
  rw [cost,carry,amount,app_assoc,app_assoc]
  have hw := isOT_app_right hs.ot
  by_cases hm : m.pairs = 0
  · obtain ⟨n,hh⟩ := Nat.exists_eq_succ_of_ne_zero (hne.resolve_right (not_not.mpr hm))
    have ht : Front d (r+1) (top (r+1) (d+1) ++ (row (d+1) (r+1) S ++ L))
        (threshold :: summands (app (weight S) a)) := by
      apply prefix_front (Mountain.row_floor h.shape _ _) (Port.row_start h.shape _ _)
      intro D N i p ρ hw' hp he' hg hc hi hv hf
      apply Deep.row_read h (hs.fleet _) hw hw' hp he' hg _ hi hv hf
      intro k hk
      exact (hc k hk).imp_right fun hu he => by rw [hu] at he;contradiction
    rw [hh,many, List.range_succ,List.flatMap_append,List.append_assoc,hm]
    refine ⟨_,prepend ht n,?_⟩
    rw [hh,hm,mulT_succ',summands_app,List.append_assoc] at he
    rw [mulT_succ'];exact he
  have ht := (Fan.row_front h (hs.fleet _) hw (hn.resolve_left hm)
    (hs.first.resolve_left hm)).extend m.pairs
  refine ⟨_,prepend ht m.triples,?_⟩
  rw [summands_app (mulT ridge _),summands_mulT_eq (x:=ridge) ⟨_,_,rfl⟩] at he
  exact he



theorem read_face (h : Reading (d+1) L a)
    (ho : isOT (app (snow m n) a) = true) :
    Read d (r+1) (face (d+1) r m n ++ L) (app (snow m n) a) := by
  rw [face,chain_end,List.append_assoc,List.append_assoc,← List.append_assoc (Port.core _ _),
    chain,List.append_assoc]
  refine ⟨_,prepend ((March.flagged h (r+1) n).extend m.pairs) m.triples,?_⟩
  rw [snow,cost,carry,app_assoc] at ho ⊢
  have he : sumN (summands (amount m) ++ [ridge,z]) = amount (inc m) := by
    rw [show [ridge,z] = [ridge] ++ [z] by rfl,← List.append_assoc,
      show [ridge] = summands ridge from rfl,← summands_app,← amount_inc]
    rw [sumN,List.foldl_append]
    change sf (add (sumN (summands (amount (inc m)))) z) = _
    rw [Mountain.total (mult_ot _),add_z_right,sf_ot (mult_ot _)]
  have ht := Graft.fold (l := summands (amount m) ++ [ridge,z]) (t := app (weight (bare n)) a)
    (by rw [he];exact ho)
  rw [he,amount,summands_app (mulT threshold _),summands_mulT_eq (x := ridge) ⟨_,_,rfl⟩] at ht
  simp only [List.append_assoc] at ht
  exact ht

#print axioms read_face
#print axioms read_mark
end Ytosk.Inverse.Arch

