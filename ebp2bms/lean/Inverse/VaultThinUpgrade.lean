import Inverse.VaultReplayProof

/-! # Upgrade proofs specialized to Basic and Context -/
namespace Ytosk.Inverse.Thin

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftCoreM <| replay [
  ``Ytosk.v_x_qr,
  ``Ytosk.V3Main.SeedPF.sv_last_facts,
  ``Ytosk.V3Main.good3_take_anyV3U,
  ``Ytosk.v_take_of_untopped,
  ``Ytosk.V3Main.SeedPF.sv_children_ctxV3,
  ``Ytosk.ALbU.upg_T_ctx,
  ``Ytosk.sv_cnt,
  ``Ytosk.ALbU.chain_high,
  ``Ytosk.ALbU.chgX_sub,
  ``Ytosk.ALbU.off_chain,
  ``Ytosk.sv_main,
  ``Ytosk.ALbU.fix_o,
  ``Ytosk.ALbU.tvis_of,
  ``Ytosk.ALbU.fix_v,
  ``Ytosk.ALbU.virt_eqs,
  ``Ytosk.V3Main.SeedPF.sv_last_v,
  ``Ytosk.ALbU.upg_sub_engine,
  ``Ytosk.ALbU.upg_virt,
  ``Ytosk.sv_agree,
  ``Ytosk.V3Main.t2CopyResV3,
  ``Ytosk.V3Main.SeedPF.sv_frameV3,
  ``Ytosk.V3Main.SeedPF.o_r_level_svV3,
  ``Ytosk.V3Main.SeedPF.seed_r_value_svV3,
  ``Ytosk.V3Main.SeedPF.x_child_eq,
  ``Ytosk.V3Main.SeedPF.child_lt_x,
  ``Ytosk.V3Main.SeedPF.cnt_eqN,
  ``Ytosk.V3Main.SeedPF.u_node,
  ``Ytosk.V3Main.SeedPF.flow_sib,
  ``Ytosk.V3Main.SeedPF.flow_top,
  ``Ytosk.V3Main.SeedPF.v_upg_takeX,
  ``Ytosk.V3Main.SeedPF.sv_ruleC,
  ``Ytosk.V3Main.SeedPF.sv_ruleB,
  ``Ytosk.V3Main.SeedPF.sv_ruleNR,
  ``Ytosk.V3Main.SeedPF.t2SVStrict_holds,
  ``Ytosk.V3Main.SeedPF.sv_rw_ofV3]

#print axioms Proved.Ytosk.ALbU.upg_virt
#print axioms Proved.Ytosk.V3Main.SeedPF.seed_r_value_svV3
#print axioms Proved.Ytosk.V3Main.SeedPF.t2SVStrict_holds
#print axioms Proved.Ytosk.V3Main.SeedPF.sv_rw_ofV3

end Ytosk.Inverse.Thin
