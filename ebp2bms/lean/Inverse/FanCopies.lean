import Inverse.FanRun

/-! # Copying nested payloads that follow a chain -/
namespace Ytosk.Inverse.Fan
open T Levels Forest
open Stack (Tree Roots)
open Principal (standard)
open Groups (liftBy lift_shift)
open Badge (Layout Floor)
open Normal (Frame feed Tail Stable empty_tree omega_psi omega_ot many block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift reset)
open March (carry peak)
open Ramp (ridge prior Edge Close Aligned Soft mass_high)
open Deep (Small Reading ground idx_lt idx_ne Fleet plain_cons tag_cons shift shift_back shift_zero shift_row shift_next shift_ground)
variable {a x y v b w u t μ η g : T} {r k d e i n s m : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Deep (ground_small small_append)
open Nested (upper_mono)
theorem sky_eq (h : Edge wT x b r y) : feed wT b r y = app b (node r y) :=
  step_append h.child h.ordered
    fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim

theorem Run.safe (h : Run g a d L x b) (ha : a = wT) :
    x = b ∧ (b < bound m s → Safe m s b) := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => exact ⟨rfl,fun _ => by simp [Safe,comps]⟩
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht _ hf ih _ =>
    subst a
    obtain ⟨rfl,hx⟩ := ih rfl
    rw [sky_eq hf]
    refine ⟨rfl,fun hl => ?_⟩
    obtain ⟨h1,h2⟩ := pieces_lt hl hf.raw
    apply (hx h1).add _ hf.raw
    rcases (bound_le h2).eq_or_lt with rfl|he
    · exact safe_child ((psi_lt_psi_z_iff.mp h2).resolve_left (lt_irrefl _)).2 hf.child
    unfold Safe
    rw [comps_nil_of_lt_Om hf.child (psi_lt_om_iff.mpr (show idx r < idx s from Strip.mono (Nat.succ_lt_succ he)))]
    simp

theorem Run.small (h : Run g a d L x b) (ha : a = wT) (hb : b < bound m s) : Small d (s+2) L := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => intro j hj;contradiction
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih _ =>
    subst a
    obtain ⟨rfl,_⟩ := Run.safe (m := m) (s := s) (by assumption : Run g wT d L x b) rfl
    rw [sky_eq hf] at hb
    obtain ⟨h1,h2⟩ := pieces_lt hb hf.raw
    apply small_append (ih rfl h1)
    rintro (_|j) hj he
    · exact ⟨show r+1 < s+2 by have := bound_le h2;omega,rfl⟩
    change entry (R ++ liftBy (d+1) M) 0 j = d at he
    have hv := (hr.read.1 (ground ht _) ho).floor (Nat.lt_of_succ_lt_succ hj)
    rw [he] at hv;omega

theorem Body.read (h : Body g wT d M y) (hy : y < bound m s) : Reading d M y ∧ Small d (s+2) M ∧ Safe m s y := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe (m := m) (s := s) rfl
    have hl := (pieces_lt hy ho).1
    exact ⟨(hr.read.1 (ground ht _) ho).sky_read,small_append (hr.small rfl hl) (ground_small ht),
      (hx hl).add (.ground ht) ho⟩


theorem bundle (hc : ∀ p ∈ S, Body g wT 0 p.1 p.2)
    (hs : ∀ p ∈ S, p.2 < bound m r) (ho : isOT (cost m S) = true)
    (hf : m = 0 ∨ Port.First S) : Bundle g m r S :=
  ⟨⟨ho,fun d p hp => by
    have h := ((hc p hp).lift d).read (hs p hp)
    exact ⟨h.1,h.2.1⟩,hs,fun p hp => ((hc p hp).read (hs p hp)).2.2,hf⟩,hc⟩

theorem Bundle.more (h : Bundle g m r S) (ht : Body g wT 0 M x) (hl : x < bound m r)
    (ho : isOT (app (cost m S) (upper x)) = true) (hn : allowed m S ∨ x ≠ z) :
    Bundle g m r (S++[(M,x)]) := by
  refine bundle ?_ ?_ (by rw [cost_more];exact ho) ?_
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.carry p hp
    rw [List.mem_singleton.mp hp];exact ht
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact h.small p hp
    rw [List.mem_singleton.mp hp];exact hl
  rcases h.first with hm|hf
  · exact .inl hm
  by_cases ha : m = 0
  · exact .inl ha
  right
  by_cases he : S = []
  · subst S
    rintro p S he;cases he
    exact fun hz => hn.elim (fun hh => (hh.resolve_left ha) rfl) (fun hh => hh (ht.sky_empty.mp hz))
  exact hf.extend he

theorem Bundle.attach (h : Bundle g m r S) (ht : Body g wT (d+1) M x)
    (hl : x < bound m r) (ho : isOT (app (cost m S) (upper x)) = true) (hn : allowed m S ∨ x ≠ z) :
    Run g (idx r) d (train d (r+1) m S ++ (d,r+2,1)::M)
      (app (cost m S) (upper x)) (app (cost m S) (upper x)) := by
  have hh := (h.more (ht.move 0) hl ho hn).run (d := d) (.inr (by simp))
  rw [train,Mountain.row_snoc,cost_more,box,shift_back ht.floor,← List.append_assoc] at hh
  exact hh

#print axioms Bundle.attach
open Mountain (Copies Above above_tag above_append printCol box_floor row_cons unitRow rises row_floor)
open Groups (lift_length)
variable {j p : Nat}

open Badge (Layout Floor)
open Deep (one_ancestor active_pos no_guard)
theorem copy_payload (he : N = A ++ liftBy (d+1) M ++ R)
    (hm : Body g wT 0 M x) (hx : x < bound m s) (hv : s+1 ≤ entry N 1 p)
    (hp : p < A.length) (j : Nat) :
    Copies N p A.length j (liftBy (d+1) M) (liftBy (d+1+j) M) := by
  refine ⟨by simp [lift_length],?_⟩
  intro k hk
  have hk' : k < M.length := by rwa [lift_length] at hk
  obtain ⟨ht,hs,_⟩ := (hm.lift (d+1)).read hx
  have hg := no_guard he ht.shape hs hp hv (i := A.length+k) (by omega) (by omega)
  have hc : col N (A.length+k) = col (liftBy (d+1) M) k := by
    rw [he,List.append_assoc,Blocks.col_right,← col_take _ hk,List.take_left]
  rw [printCol,if_neg hg,e0_of_col hc,e1_of_col hc,e2_of_col hc]
  simp [lift_shift,TRIO.shiftr01,col,List.getD_eq_getElem?_getD,hk',Nat.add_assoc]


theorem copy_row (he : N = A ++ row (d+1) (s+1) S ++ R) (hcarr : ∀ u ∈ S, Body g wT 0 u.1 u.2) (hsmall : ∀ u ∈ S, u.2 < bound m s)
    (hc : col N p = (d,s+1,0)) (hp : Above N p A.length (d+1)) (j : Nat) :
    Copies N p A.length j (row (d+1) (s+1) S) (row (d+1+j) (s+1+j) S) := by
  induction S generalizing A with
  | nil => exact ⟨rfl,fun _ hh => by contradiction⟩
  | cons m S ih =>
    obtain ⟨M,x⟩ := m
    let B := box (d+1) (s+1) M
    have he' : N = A ++ B ++ (row (d+1) (s+1) S ++ R) := by simp [he,B,row_cons]
    have hh : col N A.length = (d+1,s+2,1) := by
      rw [he',List.append_assoc];exact Blocks.col_right A (B++(row (d+1) (s+1) S ++ R)) 0
    have hl : A.length < N.length := by rw [he'];simp [B,box]
    have hg : TRIO.le1 N p A.length :=
      ⟨hp.1.trans hl,hl,.single ((par1_iff N hl).mp (above_tag hp hc hh))⟩
    rw [row_cons,row_cons]
    apply Copies.join
    · have h1 : Copies N p A.length j [(d+1,s+2,1)] [(d+1+j,s+1+j+1,1)] := by
        apply Copies.single
        rw [printCol,if_pos hg,e0_of_col hh,e1_of_col hh,e2_of_col hh];simp;omega
      have h2 := copy_payload (M := M) (d := d+1) (A := A ++ [(d+1,s+2,1)])
        (R := row (d+1) (s+1) S ++ R) (N := N) (p := p) (by simp [he',B,box])
        (hcarr (M,x) List.mem_cons_self) (hsmall (M,x) List.mem_cons_self) (e1_of_col hc).symm.le (by have := hp.1;simp;omega) j
      rw [List.length_append,show d+1+1+j = d+1+j+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (fun _ hh => hcarr _ (List.mem_cons_of_mem _ hh)) (fun _ hh => hsmall _ (List.mem_cons_of_mem _ hh))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2



theorem expand_rises (A : Mat) (d n : Nat) (hs : Bundle g m s S) :
    expand (A ++ March.unit d (s+1) m S ++ [(d+1,s+2,1)]) n =
      A ++ March.rises d (s+1) m S n :=
  March.expand_with A d (s+1) m n (fun he => copy_row he hs.carry hs.small)

#print axioms expand_rises
end Ytosk.Inverse.Fan
