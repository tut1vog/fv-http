(** * VST proof of ngx_http_parse_request_line, part 10: the contract's
    [*r] (one [fold_right_sepcon] of [req_at]) and the same fields as
    separate items of [SEP] (the form the lemmas about the states use). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs.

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
  unfold rl_post, rl_post_f, rest_at. apply sep_cons_app. reflexivity.
Qed.

(** The contract's [*r] opened into its fields. *)
Lemma req_open (P : list Prop) (Q : list localdef) shr fx buf stv verv m r (R : list mpred) :
  PROPx P (LOCALx Q (SEPx (fold_right_sepcon (req_at shr fx buf stv verv m r) :: R))) =
  PROPx P (LOCALx Q (SEPx (req_at shr fx buf stv verv m r ++ R))).
Proof. apply sep_cons_app. reflexivity. Qed.
