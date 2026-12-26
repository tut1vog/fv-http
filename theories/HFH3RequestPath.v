(** RFC 9114 §§4.1-4.4. Control-data construction, stream end and
    CONNECT transitions. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HFUri HFResource HFWebTarget
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3SessionPolicy HFH3Shutdown.
From FvHttp Require HFH3Control HFH3Transport.
Import ListNotations.

Definition path_for m u :=
  match u_path u, u_qry u with
  | [],None => pathless m
  | [],Some q => x2f :: x3f :: q
  | path,query => path ++ pre [x3f] query end.
Theorem retain_query m u q :
  u_path u = [] -> u_qry u = Some q -> path_for m u = x2f :: x3f :: q.
Proof. unfold path_for. intros P Q. now rewrite P,Q. Qed.
Definition from_uri other m u fs :=
  request_control other fs m /\ m <> s_CONNECT /\
  exists scheme, u_sch u = Some scheme /\ field_values HFH3Fields.scheme_name fs = [scheme] /\
    (web_scheme scheme -> field_values path_name fs = [path_for m u]) /\
    forall a, field_values authority_name fs = [a] -> host_port u = Some a.
Theorem ordinary_controls other fs m :
  request_control other fs m -> m <> s_CONNECT ->
  field_values method_name fs = [m] /\
  exists s p, field_values HFH3Fields.scheme_name fs = [s] /\ field_values path_name fs = [p].
Proof. intros [M [[E _]|(s & p & a & h & S & P & _)]] N; [contradiction|eauto]. Qed.

Definition negotiated local peer (ext : additional) : additional :=
  fun k f => negotiated_by_settings local peer /\ ext k f.
Theorem new_control local peer ext hop k fs f :
  layout (negotiated local peer ext) hop k fs ->
  In f fs -> pseudo (fst f) = true -> ~allowed_control k (fst f) ->
  negotiated_by_settings local peer /\ ext k f.
Proof.
  intros L I P N. destruct (each_line _ _ _ _ _ L I) as [[_ [_ [_ [A|[_ A]]]]]|[D _]];
    [contradiction|exact A|congruence].
Qed.

Theorem invalid_control ext hop other h bs :
  (forall m, ~ request_control other h m) ->
  malformed ext hop other Request (Headers h :: map Data bs).
Proof.
  intros N. split; [exists (Content [] h bs); split; [apply single_request|exact I]|].
  intros (is_ & fs & pieces & [[S [_ [m [[_ R] _]]]] | (tr & S & _)]);
    rewrite single_request in S; [|discriminate].
  injection S as _ <- _. now apply (N m).
Qed.
Inductive ending := More | NormalFin | StreamReset.
Definition finished_message ext hop other d es ended :=
  ended = NormalFin /\ accepted ext hop other d es.
Theorem fin_boundary ext hop other d es ended :
  finished_message ext hop other d es ended -> ended = NormalFin /\ complete_shape d es.
Proof.
  intros [-> (i & h & bs & [[E _]|(t & E & _)])]; split; try reflexivity.
  - exists (Content i h bs). auto.
  - exists (Ended i h bs t). auto.
Qed.
Inductive rejection := HttpError (status : nat) | EndStream | ResetStream.
Definition malformed_reply ext hop other req sent :=
  malformed ext hop other Request req /\
  exists finish, (finish = EndStream \/ finish = ResetStream) /\
    (sent = [finish] \/ exists st, 400 <= st < 600 /\ sent = [HttpError st;finish]).
Theorem respond_first ext hop other req :
  malformed ext hop other Request req ->
  malformed_reply ext hop other req [HttpError 400;ResetStream].
Proof. intros H. split; [exact H|]. exists ResetStream. split; [auto|]. right. exists 400. repeat split; lia. Qed.

Inductive tunnel_action :=
| OpenRequest (id : nat)
| TcpReady (target : bytes)
| ReplyHeaders (id : nat) (fields : list field)
| AbortTunnel (id code : nat).
Definition established ext hop other id h response actions :=
  HFH3Transport.identifiers HFH3Control.AtClient HFH3Transport.Bidi id /\
  request_message ext hop other s_CONNECT h [] None /\
  exists a st, field_values authority_name h = [a] /\ connect_endpoint a /\
    initial_response ext hop st response /\ 200 <= st < 300 /\
    actions = [OpenRequest id; TcpReady a; ReplyHeaders id response].
Theorem target_before_reply ext hop other id h response actions :
  established ext hop other id h response actions ->
  exists a, field_values authority_name h = [a] /\ connect_endpoint a /\
    actions = [OpenRequest id; TcpReady a; ReplyHeaders id response].
Proof. intros [_ [_ (a & st & A & T & _ & _ & E)]]. eauto. Qed.
Definition failure id t (actions : list tunnel_action) :=
  tcp_error t -> actions = [AbortTunnel id (message_wire ConnectError)].
Theorem tcp_abort id t actions h o r :
  teardown t h o r -> tcp_error t -> failure id t actions ->
  signalled t = StreamError ConnectError /\ actions = [AbortTunnel id 271].
Proof. intros D E F. split; [exact (tcp_problem _ _ _ _ D E)|exact (F E)]. Qed.
Definition other_direction t (actions : list transport_action) why :=
  (client_reset t -> advised (exists code, In (ResetSending code) actions) why) /\
  (client_aborts_reading t -> advised (exists code, In (StopReading code) actions) why).
Theorem paired_stop t actions :
  other_direction t actions False -> client_aborts_reading t ->
  exists code, In (StopReading code) actions.
Proof. intros [_ A] E. destruct (A E); tauto. Qed.

Definition opening ext hop other h end_of_request :=
  request_message ext hop other s_CONNECT h [] None /\ end_of_request = More.
Theorem tunnel_open ext hop other h e :
  opening ext hop other h e ->
  e = More /\ exists a, field_values authority_name h = [a] /\ connect_endpoint a.
Proof.
  intros [[[_ C] _] ->]. split; [reflexivity|exact (proj2 (proj2 (connect_target _ _ C)))].
Qed.

From FvHttp Require Import Abnf.
Definition lined ext hop fs := exists k, layout ext hop k fs.
Definition sections d es fs :=
  exists i h bs tr,
  (match tr with None => scan d es = Some (Content i h bs)
               | Some t => scan d es = Some (Ended i h bs t) end) /\
  (In fs i \/ fs = h \/ tr = Some fs).
Lemma whole_layout ext hop other d i h bs tr fs :
  whole ext hop other d i h bs tr ->
  In fs i \/ fs = h \/ tr = Some fs -> lined ext hop fs.
Proof.
  destruct d; cbn [whole].
  - intros [-> [m [[H _] [T _]]]] [I|[->|E]]; [contradiction|now exists RequestHead|].
    subst tr. now exists Trailer.
  - intros [I [st [[H _] [_ [T _]]]]] [J|[->|E]].
    + apply Forall_forall with (x:=fs) in I; [|exact J].
      destruct I as [code [[L _] _]]. now exists ResponseHead.
    + now exists ResponseHead.
    + subst tr. now exists Trailer.
  - intros [I [st [[H _] [_ [T _]]]]] [J|[->|E]].
    + apply Forall_forall with (x:=fs) in I; [|exact J].
      destruct I as [code [[L _] _]]. now exists ResponseHead.
    + now exists ResponseHead.
    + subst tr. now exists Trailer.
Qed.
Theorem bad_section ext hop other d es fs :
  sections d es fs -> ~lined ext hop fs -> malformed ext hop other d es.
Proof.
  intros (i & h & bs & [tr|] & S & I) N; split.
  - exists (Ended i h bs tr). auto.
  - intros A. apply N. exact (whole_layout _ _ _ _ _ _ _ _ _
      (accepted_ended _ _ _ _ _ _ _ _ _ S A) I).
  - exists (Content i h bs). auto.
  - intros (j & k & cs & [[P W]|(t & P & _)]); rewrite S in P; [|discriminate].
    injection P as <- <- <-. apply N. eapply whole_layout; eauto.
Qed.
Definition invalid (n v : bytes) :=
  pseudo n = false /\ (lower n <> n \/ ~ matches field_name n \/ ~ matches field_value v).
Theorem invalid_line ext hop other d es fs n v :
  sections d es fs -> In (n,v) fs -> invalid n v ->
  malformed ext hop other d es.
Proof.
  intros S F [P N]. eapply bad_section; [exact S|].
  intros [k L]. destruct (each_line _ _ _ _ _ L F) as [[E _]|[_ [E [A [B _]]]]].
  - change (pseudo n = true) in E. congruence.
  - destruct N as [D|[D|D]]; [exact (D E)|exact (D A)|exact (D B)].
Qed.
Theorem no_translation ext hop other d es fs n v why result forwarded used answered :
  sections d es fs -> In (n,v) fs -> invalid n v ->
  dispatch ext hop other d es ProcessingProxy why result forwarded used answered ->
  ~forwarded.
Proof.
  intros S F I [_ R]. destruct (R (invalid_line _ _ _ _ _ _ _ _ S F I)) as [N _ _].
  now apply N.
Qed.
