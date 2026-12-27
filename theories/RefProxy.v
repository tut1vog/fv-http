(** A fixed upstream reverse proxy. Received authorities never select a socket.
    One fresh upstream connection per request, in downstream order. *)
From Stdlib Require Import List Bool Arith Strings.String.
From FvHttp Require Import RefLife RefCalendar RefTimed RefTransport RefIngress RefEndpoint HFProxy HFAuthority.
From FvHttp Require HFIngress HFIngressRun HFIngressDecision HFIngressLines HFH1Receive.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Definition gateway := mkPx (B "ref") (fun _ => false) (fun _ => false) 64
  (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.
Lemma gateway_name : NameOk gateway.
Proof. reflexivity. Qed.

Definition eligible q :=
  match destination q with
  | VServe _ _ => negb (bytes_eqb (req_method q) s_CONNECT) &&
      negb (seen_by gateway (req_fields q)) &&
      is_nil_list (field_values s_proxy_authorization (req_fields q))
  | _ => false end.
Definition px_close q cl := cl || (snd (req_version q) =? 0).
Definition reject_response m st := mkResponse (1,1) st []
  [(s_Content_Length,dec 3);(s_connection,s_close)]
  (if bytes_eqb m s_HEAD then [] else st_bytes st) [].
Definition reject_proxy q st := rser (reject_response (req_method q) st).
Definition proxy_error st := rser (bare_answer st).
Definition unavailable q := reject_proxy q 502.

Inductive inbound_action :=
| MoreDown | EndDown | Local (reply:bytes)
| Forward (q:request) (u tail:bytes) (last:bool).
Definition proxy_in e x :=
  match server_says reader e x with
  | SRead q z cl =>
    if expects_continue q then Local (reject_proxy q 417) else if eligible q then
      match relay_req gateway q with
      | Some a => Forward q (ser a) z (px_close q cl)
      | None => Local (reject_proxy q 501) end
    else Local (reject_proxy q 403)
  | SRefuse (Some st) => Local (proxy_error st)
  | SWait => MoreDown
  | _ => EndDown end.

Theorem proxy_forward e x q u z cl : proxy_in e x = Forward q u z cl ->
  (exists c, Req lenient_req x q z c /\ cl = px_close q c) /\ eligible q = true /\
  exists a c, FwdReq Should gateway q a /\ ReqOctets strict u a c /\
    req_method a = req_method q /\ req_body a = req_body q.
Proof.
  unfold proxy_in. pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as R.
  destruct (server_says _ _ _) as [b y k|[s|]| |]; try discriminate.
  destruct (expects_continue b); [discriminate|].
  destruct (eligible b) eqn:E; [|discriminate].
  destruct (relay_req _ b) as [a|] eqn:F; [|discriminate].
  intros [= <- <- <- <-]. split; [exists k; split; [inversion R; assumption|reflexivity]|]. split; [exact E|].
  pose proof (relay_req_ok _ _ _ gateway_name F) as H.
  exists a,(negb (persistent 1 (req_fields a))). split; [exact H|].
  split; [|exact (conj (fq_method _ _ _ _ H) (fq_body _ _ _ _ H eq_refl))].
  split; [unfold ser; destruct (req_method a); discriminate|].
  intros t. apply ser_roundtrip. exact (relay_req_ser _ _ _ F).
Qed.

Inductive outbound_action :=
| MoreUp | FailedUp
| Deliver (wire residual:bytes) (again:bool).
Definition proxy_out q e x :=
  let m := req_method q in
  match client_says RoleProxy e m x with
  | CRead r z k =>
    if tunnel m (rsp_status r) || unsafe_reuse r then FailedUp else
    match relay_resp gateway m r with
    | None => FailedUp
    | Some a =>
      if interim (rsp_status r) then
        Deliver (if 1 <=? snd (req_version q) then rser a else []) z true
      else Deliver (rser a) z false end
  | CWait => MoreUp
  | _ => FailedUp end.

Theorem proxy_back q e x w z again : proxy_out q e x = Deliver w z again ->
  let m := req_method q in
  exists r a k c, Resp rlenient (finished e) m x r z k /\ FwdResp Should gateway m r a /\
    rsp_body a = rsp_body r /\ rsp_status a = rsp_status r /\
    again = interim (rsp_status r) /\
    RspOctets rstrict m (rser a) a c /\
    w = (if again && (snd (req_version q) =? 0) then [] else rser a).
Proof.
  unfold proxy_out. set (m:=req_method q).
  pose proof (client_says_ok RoleProxy e m x) as S.
  destruct (client_says _ _ _ _) as [r y k| | | |]; try discriminate.
  destruct (_ || _); [discriminate|].
  destruct (relay_resp _ _ _) as [a|] eqn:E; [|discriminate].
  assert (H : Resp rlenient (finished e) m x r y k) by (inversion S; assumption).
  pose proof (relay_resp_ok _ _ _ _ gateway_name (Resp_bodiless _ _ _ _ _ _ _ H) E) as A.
  assert (D : rsp_body a = rsp_body r) by (destruct (fr_body _ _ _ _ _ A) as [B0|[B0 _]]; [exact B0|discriminate]).
  assert (T : rsp_status a = rsp_status r) by (destruct (fr_status _ _ _ _ _ A) as [B0|[B0 _]]; [exact B0|discriminate]).
  pose proof (octets_of _ _ (relay_resp_ser _ _ _ _ E)) as O.
  destruct (interim _) eqn:I; intros [= <- <- <-];
    exists r,a,k; eexists; repeat (split; [first [eassumption|symmetry; assumption]|]).
  all: destruct (snd (req_version q)); reflexivity.
Qed.

Lemma proxy_wait e x : proxy_in e x = MoreDown -> e = EOpen.
Proof.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as R.
  unfold proxy_in. destruct (server_says _ _ _) as [q z k|[s|]| |]; try discriminate.
  - destruct (expects_continue q); [discriminate|]. destruct (eligible q); [destruct (relay_req _ _)|]; discriminate.
  - inversion R; auto.
Qed.
Lemma upstream_wait q e x : proxy_out q e x = MoreUp -> e = EOpen.
Proof.
  pose proof (client_says_ok RoleProxy e (req_method q) x) as R.
  unfold proxy_out. destruct (client_says _ _ _ _) as [r z k| | | |]; try discriminate.
  - destruct (_ || _); [discriminate|]. destruct (relay_resp _ _ _); [destruct (interim _)|]; discriminate.
  - inversion R; auto.
Qed.

Lemma proxy_persistent e x q u z : proxy_in e x = Forward q u z false ->
  ReqPersists true q.
Proof.
  intros H. destruct (proxy_forward _ _ _ _ _ _ H) as [(c & R & E) _].
  unfold px_close in E. destruct c; [discriminate|].
  apply (proj2 (kept_req_proxy _ _ _ R)). destruct (snd (req_version q)); [discriminate|apply le_n_S, Nat.le_0_l].
Qed.

Lemma proxy_error_wire m st : In st [403;417;501;502] ->
  RspOctets rstrict m (rser (reject_response m st)) (reject_response m st) CClose /\
  (m <> s_HEAD -> rsp_body (reject_response m st) <> []).
Proof.
  intros I.
  assert (O : rser_ok m (reject_response m st) = true).
  { unfold reject_response,rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
    cbn [rsp_status]. destruct I as [<-|[<-|[<-|[<-|[]]]]];
      destruct (bytes_eqb m s_CONNECT), (bytes_eqb m s_HEAD); reflexivity. }
  split.
  - pose proof (octets_of _ _ O) as U. unfold tunnel in U.
    destruct I as [<-|[<-|[<-|[<-|[]]]]]; destruct (bytes_eqb m s_CONNECT); exact U.
  - intros N. unfold reject_response. destruct (bytes_eqb m s_HEAD) eqn:E.
    + apply bytes_eqb_eq in E. contradiction.
    + destruct I as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
Qed.

(** Buffering this hop requires a whole request. Do not generate a 100
    on behalf of an HTTP/1.1 upstream. End an unsupported expectation now.
    A CONNECT is not forwarded, and its content, if it announces any, is
    not waited for: the head alone is answered and the connection ends. *)
Definition proxy_early x :=
  match preview x with
  | Some q => if expects_continue q then Some (reject_proxy q 417)
              else if bytes_eqb (req_method q) s_CONNECT then Some (reject_proxy q 403) else None
  | None => None end.
Theorem proxy_early_ok x w : proxy_early x = Some w ->
  exists q st, HeadOf x q /\ 1 <= snd (req_version q) /\
    (expects_continue q = true /\ st = 417 \/ req_method q = s_CONNECT /\ st = 403) /\
    RspOctets rstrict (req_method q) w (reject_response (req_method q) st) CClose.
Proof.
  unfold proxy_early. destruct (preview x) as [q|] eqn:E; [|discriminate].
  destruct (preview_sound _ _ E) as [H V].
  destruct (expects_continue q) eqn:M; [|destruct (bytes_eqb _ _) eqn:C; [|discriminate]];
    intros [= <-]; exists q; eexists; (split; [exact H|]); (split; [exact V|]);
    [split; [left; auto|]|split; [right; split; [now apply bytes_eqb_eq|reflexivity]|]];
    apply proxy_error_wire; cbn; auto.
Qed.

(** The downstream side as a server of HF-M2: what is forwarded was read
    by [HFIngressDecision.decision] and by [HFIngressLines.lines_checked],
    and a request with doubtful framing ends the connection. *)
Theorem proxy_read_checked e x q u z cl : proxy_in e x = Forward q u z cl ->
  (exists c, HFIngressDecision.decision no_limits Should e x (SRead q z c) /\
    HFIngressLines.lines_checked lenient_req (fun _ => False) no_limits Should e x (SRead q z c)) /\
  HFH1Receive.after_request q cl (if cl then HFIngressRun.Ended else HFIngressRun.Open).
Proof.
  intros F. destruct (proxy_forward _ _ _ _ _ _ F) as [_ [G _]].
  assert (C : HFIngress.compatible q).
  { intros M. unfold eligible in G. rewrite M in G. destruct (destination q); discriminate. }
  assert (R : exists c, server_says reader e x = SRead q z c /\ cl = px_close q c).
  { unfold proxy_in in F. destruct (server_says _ _ _) as [b y k|[s|]| |]; try discriminate.
    destruct (expects_continue b); [discriminate|]. destruct (eligible b); [|discriminate].
    destruct (relay_req _ b); [|discriminate]. injection F as -> _ -> <-. eauto. }
  destruct R as (c & R & ->). split.
  - exists c. split; [|now apply read_checked_lines].
    pose proof (verdict_decided no_limits Should e x) as W. rewrite R in W. exact (W C).
  - intros [V _]. unfold px_close. rewrite V. cbn. rewrite orb_true_r. auto.
Qed.
(** The upstream side: a response with doubtful framing is not relayed. *)
Theorem proxy_reply_checked q e x w z again : proxy_out q e x = Deliver w z again ->
  exists r k, client_says RoleProxy e (req_method q) x = CRead r z k /\
    ~ HFH1Receive.old_transfer (rsp_version r) (rsp_fields r).
Proof.
  unfold proxy_out. destruct (client_says _ _ _ _) as [r y k| | | |]; try discriminate.
  destruct (tunnel _ _ || unsafe_reuse r) eqn:U; [discriminate|]. apply orb_false_iff in U as [_ U].
  destruct (relay_resp _ _ _); [|discriminate]. intros P. exists r,k. split.
  - destruct (interim _); injection P as _ -> _; reflexivity.
  - intros O. apply old_unsafe in O. congruence.
Qed.

From FvHttp Require Import HFReceive HFProcessing RefAdequacy RefRound.
Definition relayed_post b := mkRequest (B "POST") (B "/") (1,1)
  [(s_host,B "a");(s_via,B "1.1 ref");(s_Content_Length,dec (List.length b))] b [].
Definition relayed_echo b := mkResponse (1,1) 200 []
  [(s_via,B "1.1 ref");(s_Content_Length,dec (List.length b))] b [].
Lemma via_line : field_ok (s_via,B "1.1 ref") = true.
Proof. reflexivity. Qed.
Lemma length_line b : field_ok (s_Content_Length,dec (List.length (b:bytes))) = true.
Proof.
  unfold field_ok. cbn [fst snd]. rewrite dec_flr,dec_trim,(proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
Qed.
Lemma relay_post_ok b : ser_ok (relayed_post b) = true.
Proof.
  unfold ser_ok,relayed_post. cbn [req_method req_target req_version req_fields req_body req_trailers forallb].
  rewrite length_line,dec_cl_ok by reflexivity. reflexivity.
Qed.
Lemma relay_echo_ok b : rser_ok (B "POST") (relayed_echo b) = true.
Proof.
  unfold rser_ok,rframe_ok,relayed_echo. cbn [rsp_version rsp_status rsp_reason rsp_body rsp_fields rsp_trailers forallb].
  rewrite length_line. change (bodiless _ _) with false. cbn [andb].
  rewrite dec_cl_ok by reflexivity. reflexivity.
Qed.
Theorem proxy_post b z : b <> [] ->
  proxy_in EOpen (ser (post_query b) ++ z) =
    Forward (post_query b) (ser (relayed_post b)) z false.
Proof.
  intros N. unfold proxy_in,server_says.
  rewrite (persistent_read _ _ (proj1 (arbitrary_body b)) eq_refl eq_refl).
  destruct b; [contradiction|].
  change (expects_continue _) with false. change (eligible _) with true.
  set (a := relayed_post (b::b0)).
  change (relay_req gateway _) with (if ser_ok a then Some a else None).
  unfold a. rewrite relay_post_ok. reflexivity.
Qed.
Theorem proxy_echo b z :
  proxy_out (post_query b) EOpen (rser (echo false b) ++ z) =
    Deliver (rser (relayed_echo b)) z false.
Proof.
  unfold proxy_out. change (req_method (post_query b)) with (B "POST").
  assert (E : client_says RoleProxy EOpen (B "POST") (rser (echo false b) ++ z) =
    CRead (echo false b) z CKeep).
  { pose proof (read_back _ _ z (echo_ok (B "POST") false b eq_refl eq_refl) eq_refl eq_refl) as A.
    unfold client_says in *. change (finished EOpen) with false in *.
    destruct (spec_resp _ _ _ _) in *; try exact A; try discriminate; destruct (chunked_head_dec RoleUA _ _); discriminate. }
  rewrite E. change (relay_resp _ _ _) with
    (if rser_ok (B "POST") (relayed_echo b) && true then Some (relayed_echo b) else None).
  rewrite relay_echo_ok. reflexivity.
Qed.

(** Evidence from the adapter is just the sequence of upstream reads,
    with all pending bytes carried across each read. A final response
    returns to the downstream loop and discards upstream excess bytes. *)
Inductive CompleteRelay (q:request) : ending -> bytes -> bytes -> Prop :=
| Extra e x y w :
    proxy_out q EOpen x = MoreUp -> CompleteRelay q e (x ++ y) w ->
    CompleteRelay q EOpen x w
| Info e x w z rest :
    proxy_out q e x = Deliver w z true -> CompleteRelay q e z rest ->
    CompleteRelay q e x (w ++ rest)
| Final e x w z :
    proxy_out q e x = Deliver w z false -> CompleteRelay q e x w.

Theorem proxy_series q e x w : CompleteRelay q e x w ->
  exists rs ys, FwdAll Should gateway (snd (req_version q)) false (req_method q) rs ys /\
    w = flat_map rser ys /\ Forall (fun a => exists c,
      RspOctets rstrict (req_method q) (rser a) a c) ys.
Proof.
  induction 1 as [e x y w H T I|e x w z rest H T I|e x w z H]; [exact I| |].
  - destruct (proxy_back _ _ _ _ _ _ H) as (r & a & k & c & R & A & _ & _ & M & O & W).
    destruct I as (rs & ys & F & -> & L). symmetry in M.
    destruct (snd (req_version q)) as [|v] eqn:V.
    + exists (r::rs),ys. split; [eapply FA_dropped; eauto|]. now rewrite W.
    + exists (r::rs),(a::ys). split; [apply FA_interim; auto using le_n_S, Nat.le_0_l|].
      rewrite W. split; [reflexivity|constructor; eauto].
  - destruct (proxy_back _ _ _ _ _ _ H) as (r & a & k & c & R & A & _ & _ & M & O & W).
    exists [r],[a]. split; [apply FA_final; auto|]. rewrite W.
    split; [cbn [flat_map]; now rewrite app_nil_r|constructor; [eauto|constructor]].
Qed.
