(** * TD-L2-II-A: the second, third and fourth L2 reports

    [docs/td-sigma-l2-ii-a.md] applies the method of the first report
    ([TSL2]) to three more published claims.  Most of what they need is
    already proved; this file adds only what the reports found missing,
    and each statement reuses an existing vocabulary with new parameters.

    - L2-3 (a proxy that treats a GET as having no content, a server that
      reads it by Content-Length): [get_iff_skip] is [BodyDev]'s body
      deviation, the vocabulary of the first report, at the method GET.
      A hop with deviation [d] reads the GET without content and leaves
      the content on the connection exactly when [d] skips this request;
      otherwise it reads the content, as every RFC profile does
      ([get_rfc]).  No new definition: only a new payload.
    - L2-2 (an HTTP/2 front end that forwards before checking the
      content-length): [h2_progressive] puts the three computed facts of
      [H2Stream] side by side -- the front end detects the malformed
      message, the back end has already read a second request, and the
      cap on the forwarded content keeps it to one.
    - L2-4 needs nothing new: [NgxNgx.ngx_ngx_uri_var_smuggles]. *)

From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete Main FwdSer NgxReq ReqFwd ReqFwdDev
  Pair Kettle BodyDev H2Stream.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** L2-3: the same deviation, at GET *)

Definition w_get_cl : bytes :=
  req_of ["GET /x HTTP/1.1"; "Host: a"; "Content-Length: 31"] w_prefix.

Theorem get_rfc : be_spec strict w_get_cl = Some (s2b "GET", s2b "/x", w_prefix, []).
Proof. vm_compute. reflexivity. Qed.

Theorem get_rfc_all : forall p r rest c, Req p w_get_cl r rest c -> rest = [] /\ req_body r = w_prefix.
Proof.
  intros p r rest c H.
  apply (Req_mono p lenient (profile_le_lenient p)) in H.
  destruct (spec_complete lenient _ _ _ _ H) as (r' & c' & E & Hs).
  vm_compute in E. injection E as <- <- <-.
  destruct Hs as (_ & _ & _ & _ & Hb & _).
  split; [reflexivity|]. rewrite Hb. vm_compute. reflexivity.
Qed.

Theorem get_iff_skip d :
  be_xspec d strict w_get_cl =
    if bd_skip d (s2b "GET") (s2b "/x")
    then Some (s2b "GET", s2b "/x", [], w_prefix)
    else Some (s2b "GET", s2b "/x", w_prefix, []).
Proof.
  unfold be_xspec. destruct (spec strict w_get_cl) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  assert (Hr : req_method r = s2b "GET" /\ req_target r = s2b "/x" /\ req_body r = w_prefix /\ rest = [] /\
               field_values s_transfer_encoding (req_fields r) = [])
    by (vm_compute in E; injection E; intros; subst; vm_compute; repeat split).
  destruct Hr as (Hm & Ht & Hb & -> & Hte).
  unfold skips. rewrite Hm, Ht, Hte, Hb.
  replace (negb (bytes_eqb (s2b "GET") s_CONNECT)) with true by (vm_compute; reflexivity).
  cbn [is_nil_list]. rewrite !andb_true_r. reflexivity.
Qed.

(** The proxy of the claim: it skips the content of GET requests. *)
Theorem get_hops_disagree :
  be_xspec (cl0_methods [s2b "GET"]) strict w_get_cl = Some (s2b "GET", s2b "/x", [], w_prefix) /\
  be_spec strict w_get_cl = Some (s2b "GET", s2b "/x", w_prefix, []).
Proof. split; vm_compute; reflexivity. Qed.

(** ** L2-2: detected, but already forwarded; and the cap *)

Theorem h2_progressive :
  (match front_progressive H2Msg.p_loose false H2Trans.t_base fl_cl0 [H2Trans.evil_request] [] with
   | Some (_, detected) => detected | None => false end = true) /\
  (match front_progressive H2Msg.p_loose false H2Trans.t_base fl_cl0 [H2Trans.evil_request] [] with
   | Some (x, _) =>
       match fst (Stream.stream lenient x) with
       | [_; r2] => bytes_eqb (req_target r2) [x2f; x65; x76; x69; x6c]
       | _ => false
       end
   | None => false
   end = true) /\
  (match front_progressive H2Msg.p_loose true H2Trans.t_base fl_cl0 [H2Trans.evil_request] [] with
   | Some (x, _) => Nat.eqb (length (fst (Stream.stream lenient x))) 1
   | None => false
   end = true).
Proof. split; [exact ex_progressive_detects|split; [exact ex_progressive_smuggles|exact ex_progressive_capped_safe]]. Qed.
