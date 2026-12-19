(** * VST proof of ngx_http_parse_request_line, part 10: [*r] as one
    [data_at] (the form of the contract) and field by field (the form the
    lemmas about the states use).  [unfold_data_at] on the 21-field struct
    takes about a minute, so this is a file of its own. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs.

(** [*r] as one [data_at] and as its fields. *)
Lemma req_split shr fx buf stv verv m r :
  dat shr treq (req_rep fx buf stv verv m) r = fold_right_sepcon (req_at shr fx buf stv verv m r).
Proof.
  unfold req_rep, req_at, fold_right_sepcon.
  unfold_data_at (dat shr treq _ r).
  rewrite sepcon_emp. reflexivity.
Qed.

Lemma sep_cons_app (P : list Prop) (Q : list localdef) (A : mpred) (L R : list mpred) :
  A = fold_right_sepcon L ->
  PROPx P (LOCALx Q (SEPx (A :: R))) = PROPx P (LOCALx Q (SEPx (L ++ R))).
Proof.
  intros ->. unfold PROPx, LOCALx, SEPx. extensionality rho.
  rewrite fold_right_sepcon_app. reflexivity.
Qed.

(** The contract's postcondition in the two forms. *)
Lemma rl_post_eq shr shb shs shu r b buf s cap pos m0 fx gv :
  rl_post shr shb shs shu r b buf s cap pos m0 fx gv =
  rl_post_f shr shb shs shu r b buf s cap pos m0 fx gv.
Proof.
  unfold rl_post, rl_post_f, rest_at. apply sep_cons_app. apply req_split.
Qed.
