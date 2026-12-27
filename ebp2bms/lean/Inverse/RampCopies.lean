import Inverse.RampRun

/-! # The bound for a marker depends on the index of the enclosing node -/
namespace Ytosk.Inverse.Ramp
open T Levels Forest
open Deep (Small Reading ground trail cap idx_lt idx_ne Packet Raw Fleet shift shift_back shift_zero shift_row shift_next shift_ground)
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Normal (Frame feed block)
open Mountain (Link Mass Beyond above weight row box upper Cargo weight_mem row_lift)
open Climb (spike)
open Nested (app_lt upper_mono)
variable {a x y v b w u t μ η g : T} {r k d e i n s : Nat} {A B C L R M N P : Mat}
variable {S U : Cargo}

open Deep (Safe SafeChild ground_lt pieces_lt cap_le one_le ground_small small_append)
theorem sky_eq (h : Edge wT x b r y) : feed wT b r y = app b (node r y) :=
  step_append h.child h.ordered
    fun _ h => ((Normal.small_node _ _).not_ge (le_of_lt h)).elim

theorem Run.safe (h : Run g a d L x b) (ha : a = wT) :
    x = b ∧ (b < cap s → Safe s b) := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ship | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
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
    rcases (cap_le h2).eq_or_lt with rfl|he
    · exact SafeChild ((psi_lt_psi_z_iff.mp h2).resolve_left (lt_irrefl _)).2 hf.child
    unfold Safe
    rw [comps_nil_of_lt_Om hf.child (psi_lt_om_iff.mpr (show idx r < idx s from Strip.mono (Nat.succ_lt_succ he)))]
    simp

theorem Run.small (h : Run g a d L x b) (ha : a = wT) (hb : b < cap s) : Small d (s+2) L := by
  induction h using Run.rec (motive_2 := fun _ _ _ _ _ => True) with
  | nil | ship | ridgeCase | peak | mark => exact (idx_ne _ ha).elim
  | root => contradiction
  | sky => intro j hj;contradiction
  | mk => trivial
  | @snoc a x b w u v r d L R M _ hr ht ho hf ih _ =>
    subst a
    obtain ⟨rfl,_⟩ := Run.safe (s := s) (by assumption : Run g wT d L x b) rfl
    rw [sky_eq hf] at hb
    obtain ⟨h1,h2⟩ := pieces_lt hb hf.raw
    apply small_append (ih rfl h1)
    rintro (_|j) hj he
    · exact ⟨show r+1 < s+2 by have := cap_le h2;omega,rfl⟩
    change entry (R ++ liftBy (d+1) M) 0 j = d at he
    have hv := (hr.read.1 (ground ht _) ho).floor (Nat.lt_of_succ_lt_succ hj)
    rw [he] at hv;omega

theorem Body.read (h : Body g wT d M y) (hy : y < cap s) : Reading d M y ∧ Small d (s+2) M ∧ Safe s y := by
  cases h with
  | mk hr ht ho =>
    obtain ⟨rfl,hx⟩ := hr.safe (s := s) rfl
    have hl := (pieces_lt hy ho).1
    exact ⟨(hr.read.1 (ground ht _) ho).sky_read,small_append (hr.small rfl hl) (ground_small ht),
      (hx hl).add (.ground ht) ho⟩

theorem bundle (hc : ∀ m ∈ S, Body g wT 0 m.1 m.2)
    (hs : ∀ m ∈ S, m.2 < cap r) (ho : isOT (weight S) = true) : Bundle g r S :=
  ⟨⟨ho,fun d m hm => by
    have h := ((hc m hm).lift d).read (hs m hm)
    exact ⟨h.1,h.2.1⟩,hs,fun m hm => ((hc m hm).read (hs m hm)).2.2⟩,hc⟩

theorem Bundle.more (h : Bundle g r S) (ht : Body g wT 0 M x) (hl : x < cap r)
    (ho : isOT (app (weight S) (upper x)) = true) : Bundle g r (S++[(M,x)]) := by
  refine bundle ?_ ?_ (by rw [Mountain.weight_snoc];exact ho)
  · intro m hm
    rcases List.mem_append.mp hm with hm|hm
    · exact h.carry m hm
    rw [List.mem_singleton.mp hm];exact ht
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · exact h.small m hm
  rw [List.mem_singleton.mp hm];exact hl

theorem Bundle.attach (h : Bundle g r S) (ht : Body g wT (d+1) M x)
    (hl : x < cap r) (ho : isOT (app (weight S) (upper x)) = true) :
    Run g (idx r) d (row d (r+1) S ++ (d,r+2,1)::M)
      (app (weight S) (upper x)) (app (weight S) (upper x)) := by
  have hh := (h.more (ht.move 0) hl ho).run (d := d)
  rw [Mountain.row_snoc,Mountain.weight_snoc,box,shift_back ht.floor] at hh
  exact hh

#print axioms Bundle.attach
open Mountain (Copies Above above_tag above_append printCol box_floor row_cons unitRow rises row_floor)
open Groups (lift_length)
variable {j p : Nat}

open Badge (Layout Floor)
open Deep (one_ancestor active_pos no_guard)
theorem copy_payload (he : N = A ++ liftBy (d+1) M ++ R)
    (hm : Body g wT 0 M x) (hx : x < cap s) (hv : s+1 ≤ entry N 1 p)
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


theorem copy_row (he : N = A ++ row (d+1) (s+1) S ++ R) (hs : Bundle g s S)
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
        (hs.carry (M,x) List.mem_cons_self) (hs.small (M,x) List.mem_cons_self) (e1_of_col hc).symm.le (by have := hp.1;simp;omega) j
      rw [List.length_append,show d+1+1+j = d+1+j+1 by omega] at h2
      exact h1.join h2
    have h2 := ih (A := A++B) (by rw [he',List.append_assoc (A++B)]) (bundle (fun _ hh => hs.carry _ (List.mem_cons_of_mem _ hh)) (fun _ hh => hs.small _ (List.mem_cons_of_mem _ hh)) (isOT_app_right hs.ot))
      (above_append he' hp (box_floor _ _ _))
    rw [List.length_append] at h2;exact h2


theorem expand_rises (A : Mat) (d n : Nat) (hs : Bundle g s S) :
    expand (A ++ unitRow d (s+1) S ++ [(d+1,s+2,1)]) n = A ++ rises d (s+1) S n := by
  let r := s+1
  let B := unitRow d r S
  let M := A ++ B
  let N := M ++ [(d+1,r+1,1)]
  have hl : M.length = A.length+B.length := List.length_append
  have hm : A.length < M.length := by rw [hl];simp [B,unitRow]
  have hn : N.length = M.length+1 := by simp [N]
  have he : N.length-1 = M.length := by omega
  have hd : col N A.length = (d,r,0) := by
    rw [← col_take _ hm,show N.take M.length = M from List.take_left]
    exact Blocks.col_right A B 0
  have hc : col N M.length = (d+1,r+1,1) := Blocks.col_right M [(d+1,r+1,1)] 0
  have hw : N = (A++[(d,r,0)]) ++ row (d+1) r S ++ [(d+1,r+1,1)] := by
    simp [N,M,B,unitRow]
  have ha : Above N A.length (A++[(d,r,0)]).length (d+1) := by
    simp [Above];intro l h h';omega
  have hf : Floor (d+1) (row (d+1) r S) := by
    have hh : Layout (d+1) [] := ⟨by simp,by simp⟩
    intro i;simpa using (row_floor hh r S (i := i))
  have hx := above_append hw ha (fun hi => hf hi)
  rw [show (A++[(d,r,0)] ++ row (d+1) r S) = M by simp [M,B,unitRow]] at hx
  have ht : TRIO.srow N (N.length-1) = 2 := by
    rw [he,show N = M ++ [(d+1,r+1,1)] from rfl,Sibling.row];rfl
  have hp : par N (TRIO.srow N (N.length-1)) (N.length-1) = some A.length := by
    rw [ht,he,par,above_tag hx hd hc,climb,if_pos (by rw [e2_of_col hd,e2_of_col hc];decide)]
  have hg (j : Nat) : TRIO.gcopy N A.length B.length 1 1 j = unitRow (d+j) (s+1+j) S := by
    have h1 : Copies N A.length A.length j [(d,r,0)] [(d+j,r+j,0)] := by
      apply Copies.single
      rw [printCol,if_pos (TRIO.le1_refl (by omega)),e0_of_col hd,e1_of_col hd,e2_of_col hd]
    have h2 := copy_row hw hs hd ha j
    rw [List.length_append,show d+1+j = d+j+1 by omega] at h2
    have hg : Copies N A.length A.length j B (unitRow (d+j) (s+1+j) S) := h1.join h2
    apply List.ext_getElem (by simp [hg.1])
    intro k hk hk'
    have hh := hg.2 k (by simpa using hk)
    rw [col,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk'] at hh
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_one,← entry_eq]
    rw [show (unitRow (d+j) (s+1+j) S)[k] = printCol N A.length (A.length+k) j from hh,printCol]
    by_cases ht : TRIO.le1 N A.length (A.length+k)
    · rw [if_pos (by simpa using ht),if_pos ht]
    rw [if_neg (by simpa using ht),if_neg ht]
  change expand N n = _
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1;rw [he,← entry_eq,e0_of_col hc] at this;omega) hp,ht,he]
  have hz : N.take A.length = A := by simp [N,M,List.append_assoc]
  simp only [← entry_eq,e0_of_col hc,e0_of_col hd,e1_of_col hc,e1_of_col hd]
  simp [TRIO.gexp,hz,TRIO.gcopies,hg,rises,hl]

#print axioms expand_rises
end Ytosk.Inverse.Ramp
