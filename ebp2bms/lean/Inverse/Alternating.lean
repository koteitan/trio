import Inverse.Cell

/-! # Alternating index one and omega in the expansions of (320) -/
namespace Ytosk.Inverse.Alternating
open T Levels Forest Graft
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open Normal (omega_psi omega_ot)
open Mountain (upper row box weight Cargo)
open Badge (pair marked)
open Nested (Reading Small Fleet)
variable {P M : Mat} {b x : T} {n d : Nat}

def limit (P : Mat) := Badge.ext P (3,2,0)
def stripe (d n : Nat) := copies (pair d) 2 n
def apex := upper (Om two)
def part (x : T) := node 0 (upper x)
def tower : Nat → T
  | 0 => z
  | n+1 => part (tower n)

theorem expand_limit (P : Mat) (n : Nat) : expand (limit P) n = P ++ stripe 1 n :=
  Badge.expand_copy (k := 1) (r := 0) (d := 3) (C := pair 1) ⟨by decide,rfl⟩ P
    (Badge.high_parent (c := (3,2,0)) rfl rfl) n

theorem stripe_succ (d n : Nat) : stripe d (n+1) = marked 0 d (stripe (d+2) n) := by
  rw [stripe,stripe,copies,copies,Nat.add_comm n 1,List.range_add,List.flatMap_append,
      List.flatMap_map]
  simp [pair,marked,lift_shift,TRIO.shiftr01,Nat.add_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  congr 1
  funext j
  rw [show 1 + (2 + j*2) = j*2 + 3 by omega]

theorem shift (d n : Nat) : liftBy d (stripe 0 n) = stripe d n := by
  simp [stripe,copies,pair,marked,lift_shift,TRIO.shiftr01,List.map_flatMap,
    Nat.add_comm,Nat.add_assoc]

theorem strict : StrictMono tower := by
  apply strictMono_nat_of_lt_succ
  intro i
  induction i with
  | zero => exact z_lt_psi _ _ _
  | succ n ih =>
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,ih⟩)⟩)

theorem gam_apex (n : Nat) : gam one apex n = tower n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gam,ih];rfl

theorem fs_node (n : Nat) : fs (node 0 apex) (natT n) = tower (n+1) := by
  rw [node,fs_psi_diag (by decide) (show cof apex = .big one from rfl) (by decide),gam_apex]
  rfl

theorem tower_ot (n : Nat) : isOT (tower n) = true := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [← fs_node]
    exact (omega_ot (by decide : isOT (node 0 apex) = true) rfl n).1

theorem small (d n : Nat) : Small d (stripe d n) := by
  cases n with
  | zero => intro j hj;change j < 0 at hj;omega
  | succ n =>
    rw [stripe_succ]
    rintro (_|_|j) hj he
    · exact ⟨le_rfl,rfl⟩
    · change d+1 = d at he;omega
    change entry (stripe (d+2) _) 0 j = d at he
    rw [← shift,lift_entry _ (by
      have ht := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
      rw [← shift,Groups.lift_length] at ht;exact ht)] at he
    omega

theorem empty (d : Nat) : Reading d [] z := by
  simpa [lift_nil] using Nested.ground Normal.empty_tree d

theorem read (d n : Nat) : Reading d (stripe d n) (tower n) := by
  induction n generalizing d with
  | zero => exact empty _
  | succ n ih =>
    let S : Cargo := [(stripe 0 n,tower n)]
    have hx : isOT (node 0 (upper (tower n))) = true := tower_ot (n+1)
    have hs : Fleet (d+2) S := by
      intro m hm
      rw [List.mem_singleton.mp hm]
      simp only [shift]
      exact ⟨ih _,small _ _⟩
    have he : weight S = upper (tower n) := by simp [S,weight]
    have ht : isOT (weight S) = true := he.symm ▸ isOT_arg hx
    have hv := Nested.tag_cons (r := 0) (c := upper (tower n)) hs ht (empty _) (empty d)
      (by simpa) (by rw [app_z_right,he];exact sf_ot hx) (by simpa)
    rw [stripe_succ]
    simpa [S,row,box,marked,Normal.block,shift,tower,part] using hv


structure Start (P : Mat) (b : T) : Prop extends After.Base P b where
  sorted : Low.Large P apex
  where_b : b = Pier.endArg ∨ apex ≤ b

def result (b y : T) := if b < y then psi z y z else wrap b (node 0 y)
def ceiling (b : T) := result b apex

theorem endArg_lt : Pier.endArg < apex := by decide

theorem Start.ot (h : Start P b) : isOT (ceiling b) = true := by
  unfold ceiling result
  split
  · decide
  rename_i hn
  have hh := le_of_not_gt hn
  have hb := h.seed.tree.data.2.2.ot
  have ht : isOT (app b (node 0 apex)) = true :=
    isOT_app_of (isOT_arg hb) (by decide) (by rw [← h.eq];exact h.sorted)
  refine isOT_psi_iff.mpr ⟨rfl,ht,rfl,z_le _,?_⟩
  intro q hq
  rw [comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hb _ hq).trans_le (le_app_self _ _)
  have hx : ∀ g ∈ comps z (node 0 apex), g ≤ apex := by decide
  exact ((hx _ hq).trans hh).trans_lt (lt_app_of (by decide : node 0 apex ≠ z))

theorem Start.args (h : Start P b) (ho : isOT (node 0 x) = true) (hx : x ≤ apex) :
    isOT (app b (node 0 x)) = true := by
  apply isOT_app_of (isOT_arg h.seed.tree.data.2.2.ot) ho
  intro q hq
  rw [← h.eq] at hq
  apply le_trans _ (h.sorted q hq)
  rcases hx.eq_or_lt with rfl|hl
  · exact le_rfl
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hl⟩)).le

theorem normalize (ho : isOT (node 0 (upper x)) = true)
    (ha : isOT (app b (node 0 (upper x))) = true) :
    psi z (spArg z b (node 0 (upper x))) z = result b (upper x) := by
  change psi z (step z b (idx 0) (upper x) z) z = _
  rw [result]
  split
  · rename_i hh
    have hx : lt (psi z z z) (psi one (upper x) z) = true := psi_lt_psi_z_iff.mpr (.inl (by decide))
    rw [step,if_pos ⟨hh,hx⟩,H_eq ho]
    have hu : lt (upper x) (psi (succ (idx 0)) z z) ≠ true :=
      (show Om two ≤ upper x from (show Om two ≤ Lift.W by decide).trans (Mountain.upper_ge x)).not_gt
    simp only [upper] at hu ⊢
    rw [split,if_neg hu,split,if_pos rfl,app_z_right]
  rename_i hl
  rw [step_append ho ha (fun h => (hl h).elim)];rfl

theorem Start.eval (h : Start P b) (hs : standard M) (ha : Atomic M)
    (hv : Snoc.arg M = app b (node 0 (upper x)))
    (ho : isOT (node 0 (upper x)) = true) (hx : upper x ≤ apex)
    (ht : isOT (result b (upper x)) = true) :
    Roots M (result b (upper x)) ∧ (valuation M).o 0 = result b (upper x) := by
  have hu := Snoc.root_formula ha hs.1 hs.2 (by rw [hv];exact h.args ho hx)
  rw [hv,spArg_app,← h.eq,h.seed.normal,normalize ho (h.args ho hx)] at hu
  refine ⟨?_,hu⟩
  rw [← hu]
  exact Forest.atom (consistent hs.1 hs.2) ha hs.1 hs.2 (by rw [hu];exact ht)

theorem under (n : Nat) : upper (tower n) < apex := by
  refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)
  cases n with
  | zero => exact z_lt_psi _ _ _
  | succ => exact psi_lt_om_iff.mpr (by decide : one < two)

theorem cof_ceiling (b : T) : cof (ceiling b) = .omega := by
  unfold ceiling result
  split
  · rfl
  apply (omega_psi _ _ 0).1
  rw [cof_app _ (by simp [node])];rfl

theorem fs_ceiling (b : T) (n : Nat) : fs (ceiling b) (natT n) =
    if b < apex then psi z (upper (tower n)) z else wrap b (tower (n+1)) := by
  rw [ceiling,result]
  split
  · rw [fs_psi_diag (by decide) (show cof apex = .big one from rfl) (by decide),gam_apex];rfl
  have hc : cof (app b (node 0 apex)) = .omega := by rw [cof_app _ (by simp [node])];rfl
  rw [wrap,(omega_psi _ hc _).2,fs_app _ (by simp [node]),fs_node];rfl

theorem Start.fs (h : Start P b) (n : Nat) :
    Ytosk.fs (ceiling b) (natT (n+1)) = result b (upper (tower (n+1))) := by
  rw [fs_ceiling,result]
  rcases h.where_b with rfl|hl
  · have hh : Pier.endArg < upper (tower (n+1)) := by
      refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩)
    rw [if_pos endArg_lt,if_pos hh]
  rw [if_neg hl.not_gt,if_neg ((under _).le.trans hl).not_gt];rfl

theorem fs_mono (b : T) (n : Nat) : fs (ceiling b) (natT n) < fs (ceiling b) (natT (n+1)) := by
  rw [fs_ceiling,fs_ceiling]
  split
  · exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,strict (by omega)⟩)⟩)
  exact wrap_lt _ (strict (by omega))

theorem child_value (h : Start P b) (hs : standard (limit P)) (n : Nat) :
    evaluate (expand (limit P) (n+2)) = fs (ceiling b) (natT (n+1)) := by
  have he := (trio.step ⟨_,hs⟩ (n+2)).2
  change standard (expand (limit P) (n+2)) at he
  have ht := (omega_ot h.ot (cof_ceiling b) (n+1)).1
  rw [h.fs] at ht ⊢
  rw [expand_limit] at he ⊢
  have hr := (read 1 (n+2)).simple
  have ha := hr.shape.atomic h.seed.atomic
  have hv := hr.raw h.seed h.eq (by rw [stripe_succ];simp [marked]) he
    (h.args (tower_ot (n+2)) (under _).le)
  exact (h.eval he ha hv (tower_ot (n+2)) (under _).le ht).1.value he.1 he.2

#print axioms child_value
end Ytosk.Inverse.Alternating
