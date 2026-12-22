(** Run by tools/build-e2e.sh after the build: the axioms the end-to-end
    theorems rest on, checked by tools/check-e2e-audit.py against
    e2e/axioms.txt. *)
From FvNgxE2E Require Link Joint MainLinks SatE2E ExE2E KeepLink HandLink TargetLink.
Print Assumptions FvNgxE2E.Link.nginx_c_no_smuggle.
Print Assumptions FvNgxE2E.Joint.nginx_c_sat.
Print Assumptions FvNgxE2E.MainLinks.nginx_c_no_smuggle_mc.
Print Assumptions FvNgxE2E.SatE2E.nginx_c_sat_mem.
Print Assumptions FvNgxE2E.ExE2E.nginx_c_exec_rl.
Print Assumptions FvNgxE2E.ExE2E.nginx_c_exec_rl_ret.
Print Assumptions FvNgxE2E.KeepLink.keepalive_close.
Print Assumptions FvNgxE2E.KeepLink.close_contract.
Print Assumptions FvNgxE2E.KeepLink.accepted_closes.
Print Assumptions FvNgxE2E.KeepLink.prh_keeps.
Print Assumptions FvNgxE2E.KeepLink.conn_evidence.
Print Assumptions FvNgxE2E.KeepLink.conn_profile.
Print Assumptions FvNgxE2E.HandLink.unique_body.
Print Assumptions FvNgxE2E.HandLink.conn_body.
Print Assumptions FvNgxE2E.HandLink.line_body.
Print Assumptions FvNgxE2E.HandLink.unique_first.
Print Assumptions FvNgxE2E.HandLink.conn_fields.
Print Assumptions FvNgxE2E.HandLink.line_cells.
Print Assumptions FvNgxE2E.HandLink.unique_call.
Print Assumptions FvNgxE2E.HandLink.conn_call.
Print Assumptions FvNgxE2E.HandLink.line_call.
Print Assumptions FvNgxE2E.HandLink.hand_contract_c.
Print Assumptions FvNgxE2E.HandLink.hand_total_c.
Print Assumptions FvNgxE2E.HandLink.local_contracts_c.
Print Assumptions FvNgxE2E.HandLink.conn_evidence_c.
Print Assumptions FvNgxE2E.HandLink.conn_profile_c.
Print Assumptions FvNgxE2E.TargetLink.line_body.
Print Assumptions FvNgxE2E.TargetLink.target_fields.
Print Assumptions FvNgxE2E.TargetLink.c_target.
Print Assumptions FvNgxE2E.TargetLink.c_target_of.
Print Assumptions FvNgxE2E.TargetLink.c_target_total.
Print Assumptions FvNgxE2E.TargetLink.c_target_ex.
Print Assumptions FvNgxE2E.TargetLink.local_contracts_ct.
Print Assumptions FvNgxE2E.TargetLink.conn_evidence_ct.
Print Assumptions FvNgxE2E.TargetLink.conn_profile_ct.
