(** * VST proof: ngx_http_request_body_filter (nginx-1.31.10), the dispatch. *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbChainLib RbSpecChunked RbSpecLength RbSpecFilter.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition Gprog_f : funspecs := [chunked_filter_spec ST PASSED; length_spec ST PASSED].

Lemma body_filter_ck :
  semax_body Vprog Gprog_f f_ngx_http_request_body_filter (filter_ck_spec ST PASSED).
Proof.
  start_function. Intros.
  forward.
  forward_if.
  { forward_call (gv, r, rv, x, c, cx, hasin, inl, shl, bufp, cb, base, s, pos, en, fp, h, g).
    1: solve [cancel]. Intros vret. destruct vret as [[[[[[[[[[[rc cln'] lc'] rest'] recv'] ch'] c'] pos'] s'] h'] f'] bz'].
    simpl fst in *. simpl snd in *.
    forward.
    Exists rc cln' lc' rest' recv' ch' c' pos' s' h' f' bz'. entailer!. }
  { exfalso. match goal with H : Int.repr _ = Int.zero |- _ => apply (f_equal Int.unsigned) in H end.
    destruct H0 as (_ & ? & _). rewrite Int.unsigned_repr in * by rep_lia. contradiction. }
Qed.

Lemma body_filter_len :
  semax_body Vprog Gprog_f f_ngx_http_request_body_filter (filter_len_spec ST PASSED).
Proof.
  start_function. Intros.
  forward.
  forward_if.
  { exfalso. rewrite H in *. contradiction. }
  forward_call (gv, r, shl, shm, L, rv, rbv, fp, h, g).
  1: solve [cancel]. Intros vret. destruct vret as [[[[[rc k] f'] bz'] m'] J].
  simpl fst in *. simpl snd in *.
  forward.
  Exists rc k f' bz' m' J. entailer!.
Qed.

End P.
