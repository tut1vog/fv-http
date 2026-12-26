(** The request body is delimited by actual chunk framing, and the
    decoded content is empty. The client has not sent any tunnel bytes
    ahead of the CONNECT response in the witness with empty suffix. *)
From Stdlib Require Import List Arith Bool Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Exec Response RRole Server HFContext
  HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFProxy HFRequestFields
  HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFSwitch
  HFSwitchPath Mono HFH1Detail HFIngress HFIngressRun HFIngressDecision
  HFUri HFMultiEx HFSwitchEx HFIngressSwitch.
From FvHttp Require HFIngressDecisionRun.
Import ListNotations String.StringSyntax.

Definition conn := Line cl2 origin_up (fun _ _ => False) BySent.
Definition fields := [(B "Host",B "a:80"); (B "Transfer-Encoding",B "chunked")].
Definition ask := mkRequest s_CONNECT (B "a:80") (1,1) fields [] [].
Definition head := B "CONNECT a:80 HTTP/1.1" ++ [CR;LF] ++
  B "Host: a:80" ++ [CR;LF] ++ B "Transfer-Encoding: chunked" ++ [CR;LF;CR;LF].
Definition chunks := B "0" ++ [CR;LF;CR;LF].
Definition wire_request := head ++ chunks.
Definition path := Plan ask wire_request r200 t200.
Definition decoded (fs : list field) (raw result : bytes) :=
  field_values s_transfer_encoding fs = [s_chunked] /\ raw = result.
Definition endpoint q r := req_target q = B "a:80" /\ rsp_status r = 200.
Definition closed (_ : request) (_ : handling) := False.
Definition deny (_ : request) := False.
Definition later (_ : request) (_ : resp) := False.

Lemma framed : RequestOctets strict wire_request ask false.
Proof.
  assert (F : FramedRequest strict wire_request ask [] false).
  { apply (core_sound _ 128). vm_compute. reflexivity. }
  destruct (proj1 (request_octets _ _ _ _ _) F) as [u [E O]].
  rewrite app_nil_r in E. rewrite E. exact O.
Qed.
Lemma switched : framed_ready conn path decoded [].
Proof.
  constructor; try reflexivity.
  - exact framed.
  - split; [split; reflexivity|intros; reflexivity].
  - exact t200_octets.
  - discriminate.
  - intros _ H. discriminate.
  - split; [intros r [<-|[]]; split; reflexivity|discriminate].
Qed.
Theorem both_sides : complete conn path decoded [] endpoint closed deny later.
Proof. apply handshake; [exact switched|split; reflexivity]. Qed.
Example outside_legacy : ~ compatible ask.
Proof. intros C. discriminate (proj1 (C eq_refl)). Qed.
Example no_cut_at_head : ~ exists p r c, FramedRequest strict head p r c.
Proof.
  intros (p&r&c&F).
  destruct (core_complete _ _ _ _ _ F 128 ltac:(vm_compute; lia)) as [q [k [E _]]].
  vm_compute in E. discriminate.
Qed.
Example client_boundary x y :
  ClientSays RoleUA EOpen s_CONNECT (t200 ++ y) (CRead r200 y CTunnel) /\
  buffer (handed path [] x) = x.
Proof.
  split; [|reflexivity].
  exact (proj2 (boundary _ _ _ _ _ _ _ _ x y both_sides)).
Qed.

Definition refused_path := Plan ask wire_request r403 t403.
Definition allow_decline p how := p = ask /\ how = Declined.
Definition policy p := p = ask.
Example rejected x y :
  action conn refused_path decoded [] endpoint allow_decline policy later
    (State (wire_request ++ x) [] (wire_request ++ x) Open)
    (HFIngressDecisionRun.Process ask Declined)
    (State (wire_request ++ x) [(ask,Declined)] x Open) /\
  ClientSays RoleUA EOpen s_CONNECT (t403 ++ y) (CRead r403 y CKeep).
Proof.
  split.
  - apply continue_http with (c:=false).
    + eapply request_mono; [apply profile_le_strict|]. exact (proj2 framed x).
    + reflexivity.
    + split; [reflexivity|apply persists_iff; vm_compute; auto].
    + split; [split; reflexivity|]. intros [_ [F _]]. discriminate.
  - apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
      (proj2 (t403_octets false) y)).
Qed.
Example no_http_after x ev t :
  ~ action conn path decoded [] endpoint closed deny later (handed path [] x) ev t.
Proof.
  destruct (no_return _ _ _ _ _ _ _ _ x _ _ both_sides
    (ltac:(constructor 1)) (ltac:(constructor 1))) as [_ [_ [_ [_ [_ H]]]]]. apply H.
Qed.

Example all_steps : ordered conn path decoded [] endpoint closed deny later.
Proof. apply ordered_handshake. exact both_sides. Qed.

(** A deployment can bind this parameter to its TCP connection log. *)
Theorem with_connection (tcp_open : bytes -> Prop) :
  tcp_open (B "a:80") ->
  ordered conn path decoded [] (fun q r => tcp_open (req_target q) /\ endpoint q r)
    closed deny later.
Proof.
  intros T. apply ordered_handshake. apply handshake; [exact switched|].
  split; [exact T|split; reflexivity].
Qed.
