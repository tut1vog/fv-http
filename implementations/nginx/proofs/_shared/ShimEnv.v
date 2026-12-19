(** * The shared composite environment (UL09)

    [clight/_shared/ngx_http_shim_env.c] embeds every struct of
    [clight/_shared/ngx_http_shim.h] in one object, so its Clight has all
    of the shim's struct definitions.  A unit's composite environment is
    the subset of these definitions its C uses; [cspecs_sub X.CompSpecs
    CompSpecs] says it is contained in this one (the tactic [shim_sub]
    proves it by computation), and a body verified in the unit's
    environment holds in this one ([semax_body_cenv_sub]). *)
Require Import VST.floyd.proofauto.
From NginxFV Require ngx_http_shim_env.

#[export] Instance CompSpecs : compspecs. make_compspecs ngx_http_shim_env.prog. Defined.

Ltac shim_sub :=
  split; [|split]; intros i; unfold sub_option; simpl;
  destruct (Maps.PTree.get i _) eqn:E; auto;
  revert E; compute; repeat (destruct i; try (intro E; discriminate E)); intro E; inversion E; reflexivity.
