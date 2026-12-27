import Inverse.GroveFamily

/-! # Rank and valuation of a row at the root -/
namespace Ytosk.Inverse.Grove
open T Levels Forest Graft
open Groups (liftBy lift_shift lift_length Sound)
open Stack (Tree Roots)
open Badge (Layout Floor)
open Woods (list mem sorted Ground)
open Deep (Place Slice Values Reading Outside floor Open)
open Mountain (box upper row weight Cargo no_bumps child_list Clear Between)
open Weak.Upper (threshold)
open March (Front chain)
open Port (core)
open Ramp (ridge)
variable {P A N M Q R L : Mat} {d r i j p n s k q : Nat} {x y a b c g : T} {ρ : Valn}
variable {D : Set Nat}
namespace AfterPeak
open Peak (top pair)
open Mountain (bare bare_row bare_weight bare_bundle)
variable {S : Cargo}
open Normal (block omega_psi omega_ot many)
open Principal (standard)
open Mountain (repeated repeated_weight repeated_row box_step upper_limit upper_succ upper_fs)
variable {U V : Cargo}

def matrix (S : Cargo) := unit 0 0 S
def term (S : Cargo) := psi z (arg S) z

theorem matrix_next (S : Cargo) (M : Mat) (x : T) :
    matrix (S++[(M,x)]) = matrix S ++ box 1 0 M := by
  simp [matrix,unit,snoc]

theorem next_arg (S : Cargo) (M : Mat) (x : T) :
    term (S++[(M,x)]) = wrap (arg S) (upper x) := by rw [term,add];rfl

theorem next_step (hs : Sound S) (k : Nat) :
    expand (matrix (S++[([],z)])) (k+1) = matrix S ++ Rise.chain (form S) 1 0 k := by
  have he := expand_unit hs [] 0 0 (k+1)
  rw [List.nil_append,List.nil_append,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map] at he
  rw [matrix,unit,append_form,Rise.append]
  simpa [matrix,unit,Rise.chain,Nat.add_comm,Nat.add_left_comm] using he

theorem roots (hs : Sound S) (ho : isOT (term S) = true) (hv : standard (matrix S)) :
    Roots (matrix S) (term S) := (empty_read hs ho).roots hv ho

theorem tree (hs : Sound S) (ho : isOT (term S) = true) (hv : standard (matrix S)) :
    Tree (matrix S) (term S) := by
  generalize he : term S = t at ho ⊢
  induction t using WellFounded.induction wf_OT generalizing S with
  | h t rec =>
    subst t
    have ih : ∀ U, Sound U → isOT (term U) = true → term U < term S →
        standard (matrix U) → Tree (matrix U) (term U) :=
      fun U hu hq hl hv => rec _ ⟨hq,ho,hl⟩ hu hv rfl hq
    have hr := roots hs ho hv
    induction S using List.reverseRecOn with
    | nil => exact point_tree 0
    | append_singleton S q _ =>
      obtain ⟨M,x⟩ := q
      have ht : Tree M x := hs _ (List.mem_append_right _ List.mem_cons_self)
      have hs' : Sound S := fun p hp => hs _ (List.mem_append_left _ hp)
      by_cases hm : M = []
      · subst M
        have hx : x = z := by rw [← ht.eval];rfl
        subst x
        have h0 := Sibling.take (i:=(matrix S).length) hv
        rw [matrix_next,List.take_left] at h0
        have he : term (S++[([],z)]) = Rise.value (arg S) := by rw [term,arg_next];rfl
        rw [he] at ho hr ih ⊢
        have h1 : isOT (term S) = true := ot_prefix ho
        have hb := ih S hs' h1 (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,lt_app_of (by decide)⟩)) h0
        have hf := all_families (arg S) hs' h1
        exact Rise.tree hf (Fan.read_base (empty_read hs' h1) hb hf.mass.mem)
          hv (by simp [matrix,unit]) hr (next_step hs')
      rw [matrix_next] at hv hr ⊢
      rw [next_arg] at hr ho ih ⊢
      by_cases hz : col M (M.length-1) = (0,0,0)
      · have hx := Groups.successor ht hm hz
        rw [hx] at hr ho ih ⊢
        have hu := (ht.child hm 1).1
        have hc := (upper_succ (arg S) (evaluate (expand M 1))).cof
        have hc' := (omega_psi z hc 0).1
        apply Woods.by_fs hv hr hc'
        intro n
        have hh := omega_ot ho hc' n
        let U := S ++ repeated (expand M 1) (evaluate (expand M 1)) n
        have he : fs (wrap (arg S) (upper (app (evaluate (expand M 1)) one))) (natT n) = term U := by
          rw [wrap,(omega_psi _ hc _).2,upper_fs,term];unfold U;rw [repeated_arg]
        have hm' : expand (matrix S ++ box 1 0 M) n = matrix U := by
          rw [box_step _ _ _ ht hm hz]
          simp [U,matrix,unit,form,Mountain.row_app,repeated_row]
        have hv' : standard (matrix U) := by
          rw [← hm'];exact ⟨.exp _ hv.1,expand_ne_SRO hv.1 _⟩
        rw [he] at hh
        rw [he,hm']
        exact ih _ (sound hs' (Mountain.repeated_sound hu n)) hh.1 hh.2 hv'
      have hx := (Tower.limit_cof ht hm hz).2
      obtain ⟨hc,hh⟩ := upper_limit (arg S) hx
      have hc' := (omega_psi z hc 0).1
      let H := fun N y => standard N → Tree N y
      have hd : matrix S ++ box 1 0 M = (matrix S ++ [(1,1,1)]) ++ liftBy 2 M := by
        rw [List.append_assoc];rfl
      refine (Scheme.moving_solved (D:=⟨_,hv⟩) (H:=H) (P:=[]) ?_ ht hm hz hd hr
        (fun E _ _ h _ => h E.2)).1
      refine ⟨by decide,hc',?_⟩
      intro n N hg
      have hq := omega_ot ho hc' (n+1)
      let U := S++[(N,fs x (natT (n+1)))]
      have he : fs (wrap (arg S) (upper x)) (natT (n+1)) = term U := by
        rw [wrap,(omega_psi _ hc _).2,hh];unfold U;rw [next_arg];rfl
      rw [he] at hq
      rw [he,List.append_assoc]
      have he' : matrix S ++ ([(1,1,1)] ++ liftBy 2 N) = matrix U := (matrix_next ..).symm
      rw [he']
      exact ih U (step hs' hg) hq.1 hq.2

#print axioms tree
end AfterPeak
end Ytosk.Inverse.Grove

