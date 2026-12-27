(** Conservative receive-side refinements for an HTTP/1.1 endpoint.
    This file depends only on HF and its grammar.  It does not change
    the set of runs admitted by the existing modules. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response HFContext
  HFServerRead HFClientRead HFClientConn HFDuplex.
Import ListNotations.

(** A receive operation may compose a read and a local close.  A switch
    terminates HTTP reuse too. This is a constraint on HTTP state, not a
    claim that the transport has already released its descriptor. *)
Definition EndpointPoll (c : ccfg) (s t : cconn) : Prop :=
  KRun c s t /\
  forall i r, c_got t = c_got s ++ [(i,r)] ->
    Suspect (snd (rsp_version r)) (rsp_fields r) ->
    c_mode t = MClosed \/ c_mode t = MSwitched.

(** Use SinglePoll for one atomic poll. In particular the implication
    in EndpointPoll cannot be bypassed by batching several deliveries. *)
Definition SinglePoll c s t :=
  EndpointPoll c s t /\ c_sent t = c_sent s /\
  (c_got t = c_got s \/ exists i r, c_got t = c_got s ++ [(i,r)]).

Theorem poll_no_reuse c s t u i r :
  SinglePoll c s t -> c_got t = c_got s ++ [(i,r)] ->
  Suspect (snd (rsp_version r)) (rsp_fields r) ->
  KRun c t u -> c_sent u = c_sent s /\ c_mode u <> MSend.
Proof.
  intros [[_ P] [E _]] G H R.
  specialize (P i r G H).
  destruct (client_shut c t u ltac:(destruct P; congruence) R) as [A B].
  split; congruence.
Qed.

Theorem poll_idle c s : SinglePoll c s s.
Proof.
  split; [split; [constructor|]|auto].
  intros i r G. apply (f_equal (@length (nat * response))) in G.
  rewrite length_app in G. cbn in G. lia.
Qed.

(** Conservative subset: the only explicit CONNECT length we pass to
    the service is a single canonical zero. Other spellings of zero are
    deliberately outside this subset, even when numerically equivalent. *)
Definition ConnectRisk (q : request) : Prop :=
  req_method q = s_CONNECT /\
  (field_values s_transfer_encoding (req_fields q) <> [] \/
   (field_values s_content_length (req_fields q) <> [] /\
    field_values s_content_length (req_fields q) <> [[x30]])).

Definition EndpointReply (q : request) (r : response) (n : next) : Prop :=
  ConnectRisk q -> n = Stop /\ says_close (rsp_fields r) = true /\ 400 <= rsp_status r.

Definition EndpointServe lim lv e x q r w d n :=
  ServerActs lim lv e x (Some q) [r] w d n /\ EndpointReply q r n.

Theorem risky_stops lim lv e x q r w d n :
  EndpointServe lim lv e x q r w d n -> ConnectRisk q ->
  n = Stop /\ says_close (rsp_fields r) = true /\ 400 <= rsp_status r.
Proof. intros [_ H]. exact H. Qed.

(** On every nonterminal CONNECT service path the old boundary agrees
    with ordinary method-independent framing for ANY following bytes.
    On refusal no bytes are claimed to be valid tunnel or HTTP input. *)
Theorem connect_boundary p minor q r n x :
  EndpointReply q r n -> n <> Stop -> req_method q = s_CONNECT ->
  Body p minor (req_fields q) x [] [] x false.
Proof.
  intros R N M.
  assert (T : field_values s_transfer_encoding (req_fields q) = []).
  { destruct (field_values s_transfer_encoding (req_fields q)) eqn:E; [reflexivity|].
    exfalso. apply N. assert (H : ConnectRisk q) by (split; [exact M|left; rewrite E; discriminate]). exact (proj1 (R H)). }
  destruct (field_values s_content_length (req_fields q)) as [|a l] eqn:L.
  - apply B_none; assumption.
  - assert (Z : field_values s_content_length (req_fields q) = [[x30]]).
    { assert (D : a :: l = [[x30]] \/ a :: l <> [[x30]]).
      { destruct l; [|right; discriminate].
        destruct (bytes_eqb a [x30]) eqn:A.
        - apply bytes_eqb_eq in A. now left; subst.
        - right. intros [= H]. subst. discriminate. }
      destruct D as [A|A]; [now rewrite L|].
      exfalso. apply N. assert (H : ConnectRisk q) by
        (split; [exact M|right; rewrite L; split; [discriminate|exact A]]).
      exact (proj1 (R H)). }
    apply B_length with (n:=0); try reflexivity; try exact T; rewrite Z.
    + discriminate.
    + change (Forall (matches content_length) [[x30]]). constructor; [apply matchb_spec; reflexivity|constructor].
    + change (Forall (fun e => decimal_value e = 0) [[x30]]). constructor; [reflexivity|constructor].
    + vm_compute. lia.
Qed.
