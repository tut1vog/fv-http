(** RFC 9112 §§3-4. Wire choices at a single hop. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SenderRules HFUri HFResource HFTargetUri.
Import ListNotations.

Lemma request_spaces p w0 m w1 t w2 v w3 :
  lenient_request_line p = true ->
  matches (RStar lenient_ws) w0 -> matches (RPlus lenient_ws) w1 ->
  matches (RPlus lenient_ws) w2 -> matches (RStar lenient_ws) w3 ->
  matches method_r m -> matches Grammar.request_target t -> matches HTTP_version v ->
  ReqLine p (w0 ++ m ++ w1 ++ t ++ w2 ++ v ++ w3) (m, t, version_of v).
Proof. apply RL_lenient. Qed.
Lemma status_spaces rp w0 v w1 s rest :
  lenient_status_line rp = true ->
  matches (RStar lenient_ws) w0 -> matches (RPlus lenient_ws) w1 ->
  matches HTTP_version v -> matches status_code s ->
  starts_lws rest = true -> matches reason_phrase (trim_lws rest) ->
  StatusLine rp (w0 ++ v ++ w1 ++ s ++ rest) (version_of v) (decimal_value s) (trim_lws rest).
Proof. apply SL_lenient. Qed.
Definition HostFrom (u : uref) (fs : list field) :=
  field_values s_host fs = [match host_port u with Some hp => hp | None => [] end].
Lemma absent_authority u fs :
  u_auth u = None -> HostFrom u fs -> field_values s_host fs = [[]].
Proof. unfold HostFrom, host_port. intros ->. auto. Qed.
Lemma host_single u fs :
  HostFrom u fs -> length (field_values s_host fs) = 1.
Proof. intros H. rewrite H. reflexivity. Qed.
Lemma host_400 m t x fs rest :
  Head strict x (m,t,(1,1)) fs rest -> target_ok strict m t = true ->
  host_ok 1 fs = false -> Must400 x.
Proof. intros. exists m,t,1,fs,rest. auto. Qed.
Lemma direct sw m sc a p q :
  bytes_eqb m s_CONNECT = false -> (bytes_eqb m s_OPTIONS && sw) = false ->
  SenderRules.request_target ToOrigin sw m sc a p q = path_query p q.
Proof. unfold SenderRules.request_target. intros -> ->. reflexivity. Qed.
Lemma slash_when_empty q :
  path_query [] q = [x2f] ++ match q with Some v => x3f :: v | None => [] end.
Proof. reflexivity. Qed.
Lemma via_proxy sw m sc a p q :
  bytes_eqb m s_CONNECT = false -> (bytes_eqb m s_OPTIONS && sw) = false ->
  SenderRules.request_target ToProxy sw m sc a p q = target_uri sc a p q.
Proof. unfold SenderRules.request_target. intros -> ->. reflexivity. Qed.
Definition ConnectTarget (hp target : bytes) :=
  matches authority_form hp /\ target = hp.
Lemma connect_only d wide sc hp p q :
  matches authority_form hp ->
  ConnectTarget hp (SenderRules.request_target d wide s_CONNECT sc hp p q).
Proof. intros H. split; [assumption|reflexivity]. Qed.
Lemma wide_target d sc a p q :
  SenderRules.request_target d true s_OPTIONS sc a p q =
  match d with ToOrigin => [x2a] | ToProxy => sc ++ s_scheme_sep ++ a end.
Proof. apply server_wide_options_target. Qed.
Lemma last_options sc a :
  SenderRules.request_target ToOrigin true s_OPTIONS sc a [] None = [x2a].
Proof. reflexivity. Qed.
Lemma absolute_inbound cx q : form_of (req_method q) (req_target q) = FAbsolute ->
  target_of cx q = Some (parse_ref (req_target q)).
Proof. unfold target_of. intros ->. reflexivity. Qed.
