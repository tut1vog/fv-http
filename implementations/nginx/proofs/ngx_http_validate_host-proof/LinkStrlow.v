(** * MC03: the [ngx_strlow] contract of [ngx_http_validate_host] is closed

    [Verif_host.body_ngx_http_validate_host] assumes [ngx_strlow_spec]
    (its [Gprog] entry, the contract registered as [nginx/ngx_strlow-ideal]
    in [callee-contracts.tsv]).  The same file proves [ngx_strlow]'s body
    against exactly that spec, in the same composite environment and with
    the same [Vprog]: [f_ngx_strlow] is in this unit's Clight program (the C
    copy is cut verbatim from nginx's [ngx_string.c] by
    [scripts/extract.sh]).  Its own [Gprog] holds only its own spec:
    [ngx_strlow] calls nothing.  So this entry of the caller's [Gprog] is no
    longer an assumption: it has a body proof with no further callee
    contract.

    fv-nginx proves a more general ideal ([ngx_strlow-proof],
    [Verif_strlow_inplace]: separate or identical buffers) and derives
    this spec from it ([strlow_ideal_sub]); the caller uses only the
    separate-buffer form, so porting the general proof is not needed. *)
Require Import VST.floyd.proofauto.
From NginxFV Require Import Verif_host ngx_http_host_extract.

Theorem strlow_linked :
  Gprog = [ngx_pnalloc_spec; ngx_strlow_spec] /\
  Gprog_strlow = [ngx_strlow_spec] /\
  semax_body Vprog Gprog_strlow f_ngx_strlow ngx_strlow_spec.
Proof.
  split; [reflexivity | split; [reflexivity | exact body_ngx_strlow]].
Qed.

(** MC-F01: the closure matches the caller.  The caller's [Gprog] [G] and
    composite environment [c] are read off the caller's own [semax_body]
    theorem (no restatement): the contract is an entry of [G], the body
    proved is the callee program's definition of the contract's
    identifier, and the body proof holds in [c]. *)
Theorem strlow_matches_caller :
  ltac:(let t := type of body_ngx_http_validate_host in
        lazymatch t with @semax_body _ ?G ?c _ _ =>
          exact (In ngx_strlow_spec G /\
                 In (fst ngx_strlow_spec, Gfun (Ctypes.Internal f_ngx_strlow)) (prog_defs prog) /\
                 @semax_body Vprog Gprog_strlow c f_ngx_strlow ngx_strlow_spec) end).
Proof.
  split; [|split].
  - unfold Gprog. repeat (first [left; reflexivity | right]).
  - simpl. repeat (first [left; reflexivity | right]).
  - exact body_ngx_strlow.
Qed.
