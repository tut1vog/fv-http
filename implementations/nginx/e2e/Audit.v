(** Run by tools/build-e2e.sh after the build: the axioms the end-to-end
    theorems rest on, checked by tools/check-e2e-audit.py against
    e2e/axioms.txt. *)
From FvNgxE2E Require Link Joint MainLinks SatE2E ExE2E KeepLink.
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
