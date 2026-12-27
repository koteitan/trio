import Inverse.VaultThinMiddle

/-! # Specialize the middle-column lemmas to the deletion estimates. -/
namespace Ytosk.Inverse.Thin

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftCoreM <| replay [
  ``Ytosk.v_take_of_untopped,
  ``Ytosk.par0_q_t2,
  ``Ytosk.topP_C,
  ``Ytosk.vq_eq_gexp,
  ``Ytosk.V3Main.t2CopyResV3,
  ``Ytosk.V3Main.SeedPF.qn_frameV3,
  ``Ytosk.V3Main.SeedPF.o_r_level_qnV3,
  ``Ytosk.qnS_ot,
  ``Ytosk.V3Main.SeedPF.seed_r_value_qnV3,
  ``Ytosk.ALbB.base_qn,
  ``Ytosk.qn_vqlt,
  ``Ytosk.qn_sigmaB,
  ``Ytosk.qn_Bc,
  ``Ytosk.V3Main.good3_take_anyV3U,
  ``Ytosk.V3Main.SeedPF.qnRel_of,
  ``Ytosk.qnUncRes_of_sibV] ((substitutions.insert ``Ytosk.leaf_M_side ``last_leaf).insert
    ``Ytosk.V3Main.SeedPF.qn_take_t1LV3 ``middle)

#print axioms Proved.Ytosk.ALbB.base_qn
#print axioms Proved.Ytosk.V3Main.SeedPF.qnRel_of
#print axioms Proved.Ytosk.qnUncRes_of_sibV

end Ytosk.Inverse.Thin
