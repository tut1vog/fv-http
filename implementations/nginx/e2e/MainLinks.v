(** * MC09: the closed main-path contracts, in the kernel of the end-to-end theorem

    [Link.code_contracts] is the seven [semax_body] theorems the composed
    theorem rests on; each assumes the callee contracts in its unit's
    [Gprog].  MC (docs/main-contracts.md, [main-links.tsv]) closes five of
    the eighteen: for each, a body proof of that same [Gprog] entry in the
    unit's composite environment.  This file states them in the build of
    [Link.nginx_c_no_smuggle] (tools/build-e2e.sh: every unit under its own
    prefix [NginxFV.<Tag>], one Rocq kernel), so the funspec the body proof
    is about is checked to be the very entry of the [Gprog] that
    [code_contracts] uses.

    - [MainLinks]: the statements, read off with [type of] (no contract is
      restated): [ngx_strlow] (Host), [ngx_http_process_header_line] and
      [ngx_strcasestrn] with its callee [ngx_strncasecmp] (Conn),
      [ngx_strncasecmp] for [ngx_http_process_request_header] (Prh) and for
      [ngx_http_proxy_create_request] (Pcr), each with its [In ... Gprog].
    - [nginx_c_no_smuggle_mc]: [Link.nginx_c_no_smuggle] and [MainLinks]
      in one statement; tools/check-e2e.py --audit checks its axioms. *)

From Stdlib Require Import List.
Require Import VST.floyd.proofauto.
From NginxFV.Host Require LinkStrlow.
From NginxFV.Conn Require LinkHl LinkStrcasestrn.
From NginxFV.Prh Require LinkStrncasecmp.
From NginxFV.Pcr Require LinkStrncasecmpPcr.
From FvNgxE2E Require Link.

Definition MainLinks : Prop :=
  ltac:(let a := type of NginxFV.Host.LinkStrlow.strlow_linked in
        let b := type of @NginxFV.Conn.LinkHl.hl_linked in
        let c := type of NginxFV.Conn.LinkStrcasestrn.body_strcasestrn_caller_env in
        let c' := type of @NginxFV.Conn.LinkStrcasestrn.strcasestrn_in_gprog in
        let d := type of NginxFV.Conn.LinkStrcasestrn.body_strncasecmp_strn_env in
        let d' := type of NginxFV.Conn.LinkStrcasestrn.strncasecmp_in_strn_gprog in
        let e := type of NginxFV.Prh.LinkStrncasecmp.body_strncasecmp_caller_env in
        let e' := type of NginxFV.Prh.LinkStrncasecmp.strncasecmp_in_gprog in
        let f := type of NginxFV.Pcr.LinkStrncasecmpPcr.body_strncasecmp_pcr_env in
        let f' := type of NginxFV.Pcr.LinkStrncasecmpPcr.strncasecmp_in_gprog in
        exact (a /\ b /\ (c /\ c') /\ (d /\ d') /\ (e /\ e') /\ (f /\ f'))).

Theorem main_links : MainLinks.
Proof.
  exact (conj NginxFV.Host.LinkStrlow.strlow_linked
        (conj (@NginxFV.Conn.LinkHl.hl_linked)
        (conj (conj NginxFV.Conn.LinkStrcasestrn.body_strcasestrn_caller_env
                    (@NginxFV.Conn.LinkStrcasestrn.strcasestrn_in_gprog))
        (conj (conj NginxFV.Conn.LinkStrcasestrn.body_strncasecmp_strn_env
                    NginxFV.Conn.LinkStrcasestrn.strncasecmp_in_strn_gprog)
        (conj (conj NginxFV.Prh.LinkStrncasecmp.body_strncasecmp_caller_env
                    NginxFV.Prh.LinkStrncasecmp.strncasecmp_in_gprog)
              (conj NginxFV.Pcr.LinkStrncasecmpPcr.body_strncasecmp_pcr_env
                    NginxFV.Pcr.LinkStrncasecmpPcr.strncasecmp_in_gprog)))))).
Qed.

Definition NginxCMain : Prop :=
  ltac:(let t := type of FvNgxE2E.Link.nginx_c_no_smuggle in exact (t /\ MainLinks)).

Theorem nginx_c_no_smuggle_mc : NginxCMain.
Proof. exact (conj FvNgxE2E.Link.nginx_c_no_smuggle main_links). Qed.
