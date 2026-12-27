(** HTTP/1.1 examples and regressions: the client, the proxy and an origin
    server in one execution, so that [RefRelayJoint.Joint] is about
    something; messages that break off; and orders of events that the
    lifetimes do not accept. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFServerRead HFClientConn HFServerConn HFConn HFExpectConn HFPipe HFContext HFClientRead HFSeq HFAssoc.
From FvHttp Require Import RefServer RefRender RefLife RefClient RefOutbound RefTransport RefRelay RefRelayJoint RefWalk RefOriginRun RefProxy RefDesk RefIncomplete RefClosing.
From FvHttp Require Import HFProxy.
From FvHttp Require HFUri HFH1Lifetime RefUser RefEntries HFField HFTrailerRelay HFTranslateTrailers HFFieldPolicyRoute.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Abbreviation B := HFUri.B.
Definition crlf := [CR;LF].

(** ** Three programs' machines together *)
Local Abbreviation J := (Joint ua origin early_decision BySent).
Lemma client_moves t r kd svs ev : J t r kd svs -> Begins (c_all (paced_client kd ev)) (d_sent (ledger t)) -> c_end (paced_client kd ev) = c_end kd -> J t r (paced_client kd ev) svs.
Proof.
  intros H A E. assert (S : paced_client kd ev = kd \/ KStep ua kd (paced_client kd ev)).
  { destruct ev; cbn [paced_client]; try apply client_step. destruct (may_start kd); [apply client_step|now left]. }
  destruct S as [->|S]; [exact H|]. eapply JT_client; [exact H|exact S|exact A|]. rewrite E. apply fin_same.
Qed.
(** The origin server goes on: any part of a run with care. *)
Lemma origin_moves t r kd l m i u s past new s' past' : J t r kd (l ++ (s,past) :: m) -> nth_error (d_ups (ledger t)) (length l) = Some (i,u) ->
  Walk origin early_decision (s' :: past') -> s' :: past' = new ++ s :: past -> s_end s = EOpen -> Forall (fun x => s_end x = EOpen /\ Begins (s_all x) (u_sent u)) new ->
  J t r kd (l ++ (s',past') :: m).
Proof.
  intros H N. revert s' past'. induction new as [|a new IH]; intros s' past' W E O F; injection E as -> ->; [exact H|].
  inversion F as [|? ? [O1 B1] F']; subst.
  assert (Y : exists s2 p2, new ++ s :: past = s2 :: p2) by (destruct new; cbn; eauto). destruct Y as (s2 & p2 & Y). rewrite Y in *.
  inversion W as [|? ? ? W0 St Ca Ex]; subst.
  eapply JT_server; [exact (IH s2 p2 W0 eq_refl O F')|exact N|exact St|exact Ex|exact (ca_early _ _ _ _ Ca)|exact B1|]. rewrite O1. intros _ Z. discriminate Z.
Qed.

Definition get := B "GET / HTTP/1.1" ++ crlf ++ B "Host: a" ++ crlf ++ crlf.
(** What the program does by itself, and with a report. *)
Definition does r := snd (relay_next r).
Definition told_ r o := relay_did r o.
Definition k1 := paced_client cfresh (RefClient.Start get).
Definition k2 := paced_client k1 (Sent (length get)).
Definition r1 := told_ relay_open (FromDown get).
Definition r2 := does r1.
Definition sent_up := match r_phase r2 with Calling _ u _ _ => u | _ => [] end.
Definition r3 := told_ r2 Connected.
Definition r4 := does (told_ r3 (SentUp (length sent_up))).
Definition asked_up := match server_says reader EOpen sent_up with SRead q _ _ => q | _ => mkRequest [] [] (1,1) [] [] [] end.
Definition ok := reply asked_up false.
Definition came_up := snd (fst ok).
Definition r5 := does (told_ r4 (FromUp came_up)).
Definition sent_down := r_out r5.
Definition r6 := told_ r5 (SentDown (length sent_down)).
Definition k3 := paced_client k2 (Input sent_down).
Definition k4 := paced_client k3 Poll.
Definition t6 := [Came get; Opened; UpPut sent_up; UpCame came_up; Put sent_down].
Lemma firstn_whole {A} (l : list A) : firstn (length l) l = l.
Proof. apply firstn_all. Qed.
Ltac on_wires := constructor; [split; [exists []; vm_compute; reflexivity|intros _ E; vm_compute in E; discriminate E]|].

Theorem one_get : exists s past, J t6 r6 k4 [(s,past)] /\ r_phase r6 = Listening /\ r_out r6 = [] /\
  exists rr, c_got k4 = [(0,rr)] /\ rsp_status rr = 200 /\ rsp_body rr = B "REF" /\ c_mode k4 = MSend.
Proof.
  assert (J2 : J [] relay_open k2 []).
  { apply client_moves; [apply client_moves; [constructor|exists []; reflexivity|vm_compute; reflexivity]|exists []; vm_compute; reflexivity|vm_compute; reflexivity]. }
  assert (J3 : J [Came get] r1 k2 []).
  { refine (JT_did _ _ _ _ _ _ _ _ _ (Came get) J2 (T_came get) _). on_wires. intros [|c] i u N; discriminate N. }
  assert (J4 : J [Came get] r2 k2 []) by exact (JT_next _ _ _ _ _ _ _ _ J3).
  assert (J5 : J [Came get;Opened] r3 k2 [(sfresh,[])]).
  { refine (JT_did _ _ _ _ _ _ _ _ Connected Opened J4 _ _); [vm_compute; constructor|]. on_wires.
    intros [|[|c]] i u N; try discriminate N. injection N as <- <-. split; [exists []; reflexivity|intros _ E; discriminate E]. }
  assert (J6 : J [Came get;Opened;UpPut sent_up] (told_ r3 (SentUp (length sent_up))) k2 [(sfresh,[])]).
  { refine (JT_did _ _ _ _ _ _ _ _ (SentUp (length sent_up)) (UpPut sent_up) J5 _ _).
    - rewrite <- (firstn_whole sent_up) at 2. replace (fst (relay_next r3)) with (WriteUp sent_up) by (vm_compute; reflexivity). now constructor.
    - on_wires. intros [|[|c]] i u N; try discriminate N. injection N as <- <-. split; [exists []; reflexivity|intros _ E; discriminate E]. }
  pose proof (JT_next _ _ _ _ _ _ _ _ J6) as J7. change (snd (relay_next (told_ r3 (SentUp (length sent_up))))) with r4 in J7.
  (* the origin server reads the request and answers it *)
  assert (Rd : server_says reader EOpen sent_up = SRead asked_up [] false) by (vm_compute; reflexivity).
  pose proof (tend_read [] [] EOpen [] [] [] None [] tended_fresh sent_up eq_refl eq_refl) as T1. cbn [app] in T1.
  destruct ok as [[a w] c] eqn:Ok. assert (Kc : c = CKeep) by (transitivity (snd ok); [now rewrite Ok|vm_compute; reflexivity]). subst c.
  destruct (emit_answer original sent_up sent_up EOpen [] [] [] None _ asked_up [] false a w (Forall_nil _) T1 (or_introl eq_refl) Rd ltac:(exact Ok)) as (s & past & g & T2 & Sh & _ & P).
  assert (Cl : connection_close asked_up false = false) by (vm_compute; reflexivity). rewrite Cl in *. subst s.
  destruct (writing _ _ T2 (or_introl eq_refl)) as [T3 _]. subst past.
  match type of T3 with tended (?s1 :: ?p1) => set (s := s1) in *; set (past := p1) in * end.
  assert (O : s_out s = came_up) by (transitivity w; [reflexivity|unfold came_up; now rewrite Ok]).
  assert (J8 : J [Came get;Opened;UpPut sent_up] r4 k2 [(s,past)]).
  { refine (origin_moves _ _ _ [] [] 0 (mkUp sent_up [] EOpen) sfresh [] [_;_;_;_] s past J7 eq_refl (proj1 T3) eq_refl eq_refl _).
    repeat constructor; try reflexivity; exists []; vm_compute; reflexivity. }
  clearbody s past. clear - J8 O. exists s,past.
  assert (J9 : J [Came get;Opened;UpPut sent_up;UpCame came_up] (told_ r4 (FromUp came_up)) k2 [(s,past)]).
  { refine (JT_did _ _ _ _ _ _ _ _ (FromUp came_up) (UpCame came_up) J8 _ _).
    - replace (fst (relay_next r4)) with ReadUp by (vm_compute; reflexivity). constructor.
    - on_wires. intros [|[|c]] i u N; try discriminate N. injection N as <- <-. cbv zeta. replace (s_out (fst (server_at [(s,past)] 0))) with came_up by (symmetry; exact O). split; [exists []; now rewrite app_nil_r|intros _ E; discriminate E]. }
  pose proof (JT_next _ _ _ _ _ _ _ _ J9) as J10. change (snd (relay_next (told_ r4 (FromUp came_up)))) with r5 in J10.
  assert (J11 : J t6 r6 k2 [(s,past)]).
  { refine (JT_did _ _ _ _ _ _ _ _ (SentDown (length sent_down)) (Put sent_down) J10 _ _).
    - rewrite <- (firstn_whole sent_down) at 2. replace (fst (relay_next r5)) with (WriteDown sent_down) by (vm_compute; reflexivity). now constructor.
    - on_wires. intros [|[|c]] i u N; try discriminate N. injection N as <- <-. cbv zeta. replace (s_out (fst (server_at [(s,past)] 0))) with came_up by (symmetry; exact O). split; [exists []; now rewrite app_nil_r|intros _ E; discriminate E]. }
  split; [apply client_moves; [apply client_moves; [exact J11|exists []; vm_compute; reflexivity|vm_compute; reflexivity]|exists []; vm_compute; reflexivity|vm_compute; reflexivity]|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. eexists. split; [vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity.
Qed.

(** ** Breaking off *)
Definition short := B "HTTP/1.1 200 OK" ++ crlf ++ B "Content-Length: 5" ++ crlf ++ crlf ++ B "ab".
Definition half := B "HTTP/1.1 200 OK" ++ crlf ++ B "Transfer-Encoding: chunked" ++ crlf ++ crlf ++ B "2" ++ crlf ++ B "ab".
(** The client reports nothing and gives up, on either kind of end; *)
Definition after_get y e := RefUser.mkUser (paced_client (paced_client k2 (Input y)) (RefClient.Ended e)) [] false None false.
Example client_gives_up : map (fun p => let (y,e) := p : bytes * ending in let (c,v) := RefUser.user_next (after_get y e) in (c, c_mode (RefUser.u_conn v), length (c_got (RefUser.u_conn v))))
    [(short,EFin);(short,ELost);(half,EFin);(half,ELost)] = repeat (RefUser.Broken,MClosed,0) 4.
Proof. vm_compute. reflexivity. Qed.
(** the proxy puts 502 in its place and closes, and so for a response that
    the end alone delimits, when the connection is lost; *)
Definition unended := B "HTTP/1.1 200 OK" ++ crlf ++ crlf ++ B "ab".
Definition down_status (o : bytes) := match client_says RoleUA EFin (B "GET") o with CRead r _ _ => (rsp_status r, says_close (rsp_fields r)) | _ => (0,false) end.
Definition relayed y e := let '(o,r) := relay_next (told_ (told_ r4 (FromUp y)) (UpEnds e)) in (o, r_phase r, down_status (r_out r)).
Example proxy_answers_502 : map (fun p => relayed (fst p) (snd p)) [(short,EFin);(half,EFin);(half,ELost);(unended,ELost)] = repeat (Release,Finishing,(502,true)) 4.
Proof. vm_compute. reflexivity. Qed.
(** while its orderly end completes it. *)
Example ended_is_whole : relayed unended EFin = (Release,Listening,(200,false)).
Proof. vm_compute. reflexivity. Qed.
(** A partial response whose Connection names the field that says which part
    it is cannot be forwarded: without that field nobody could tell. The
    proxy puts 502 in its place; without such an option it relays the part. *)
Definition part_of (opts : bytes) := B "HTTP/1.1 206 Partial Content" ++ crlf ++ opts ++ B "Content-Type: text/plain" ++ crlf ++ B "Content-Range: bytes 0-1/5" ++ crlf ++ B "Content-Length: 2" ++ crlf ++ crlf ++ B "ab".
Theorem part_needs_range : map (fun o => relayed (part_of o) EFin) [[];B "Connection: x-other" ++ crlf;B "Connection: content-range" ++ crlf;B "Connection: Content-Type" ++ crlf] =
  [(Release,Listening,(206,false));(Release,Listening,(206,false));(Release,Finishing,(502,true));(Release,Finishing,(502,true))].
Proof. vm_compute. reflexivity. Qed.
(** A name repeated by the upstream server (REF-F14). ETag is one line by
    its definition, and an upstream server that writes two breaks its own
    rule. The proxy accepts the response, as HF's reading lets it, and
    forwards both lines as they came. So [LinesOk] of what goes out does
    not follow from what the proxy accepts, and in this execution HF's
    entry on relayed trailers does not hold. *)
Definition two_tags := B "HTTP/1.1 200 OK" ++ crlf ++ B "ETag: ""a""" ++ crlf ++ B "ETag: ""b""" ++ crlf ++ B "Content-Length: 2" ++ crlf ++ crlf ++ B "ab".
Definition r5' := told_ r4 (FromUp two_tags).
Definition tags_exchange := match r_phase r5' with
  | Hearing q _ last e x => match client_says RoleProxy e (req_method q) x with
      | CRead u _ _ => match relay_req gateway q, relay_resp gateway (req_method q) u with Some a, Some b => Some (q,a,u,relayed_as last b) | _, _ => None end
      | _ => None end
  | _ => None end.
Theorem repeated_etag_forwarded : exists q a u d,
  RelayExec [Came get;Opened;UpPut sent_up;UpCame two_tags] r5' /\ tags_exchange = Some (q,a,u,d) /\
  fst (relay_next r5') = Release /\ r_out (snd (relay_next r5')) = rser d /\
  field_values (B "etag") (rsp_fields d) = [B """a""";B """b"""] /\ (forall au, ~ HFField.LinesOk (HFField.std au) (rsp_fields d)) /\
  forall au valid chain needed, ~ HFTrailerRelay.relay_response Should (HFField.std au) needed (HFTranslateTrailers.One false) valid (req_fields a) chain (rsp_fields u) (rsp_trailers u)
    (HFFieldPolicyRoute.ClearHop (rsp_fields u) (rsp_fields u)) (rsp_fields d) (rsp_trailers d).
Proof.
  assert (X : RelayExec [Came get;Opened;UpPut sent_up;UpCame two_tags] r5').
  { assert (X1 : RelayExec [Came get] r1) by exact (RX_did [] relay_open _ _ RX_open (T_came get)).
    assert (X2 : RelayExec [Came get] r2) by exact (RX_next _ _ X1).
    assert (X3 : RelayExec [Came get;Opened] r3) by (refine (RX_did [Came get] r2 _ _ X2 _); vm_compute; constructor).
    assert (X4 : RelayExec [Came get;Opened;UpPut sent_up] r4).
    { apply RX_next. refine (RX_did [Came get;Opened] r3 (SentUp (length sent_up)) (UpPut sent_up) X3 _). rewrite <- (firstn_whole sent_up) at 2. replace (fst (relay_next r3)) with (WriteUp sent_up) by (vm_compute; reflexivity). now constructor. }
    refine (RX_did [Came get;Opened;UpPut sent_up] r4 _ _ X4 _). replace (fst (relay_next r4)) with ReadUp by (vm_compute; reflexivity). constructor. }
  destruct tags_exchange as [[[[q a] u] d]|] eqn:E; [|exfalso; vm_compute in E; discriminate E].
  exists q,a,u,d. split; [exact X|]. split; [reflexivity|].
  assert (F : field_values (B "etag") (rsp_fields d) = [B """a""";B """b"""] /\ r_out (snd (relay_next r5')) = rser d /\ fst (relay_next r5') = Release /\
    exists b last, relay_req gateway q = Some a /\ relay_resp gateway (req_method q) u = Some b /\ d = relayed_as last b).
  { vm_compute in E. injection E as <- <- <- <-. do 3 (split; [vm_compute; reflexivity|]). eexists. exists false. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; reflexivity]. }
  destruct F as (F & O & G & b & last & Ra & Rb & Ed). split; [exact G|]. split; [exact O|]. split; [exact F|].
  assert (N : forall au, ~ HFField.LinesOk (HFField.std au) (rsp_fields d)).
  { intros au L. specialize (L (B "etag")). rewrite F in L. specialize (L (Nat.le_refl 2)). destruct au; discriminate L. }
  split; [exact N|]. intros au valid chain needed H. apply (N au). rewrite Ed in H |- *.
  apply (RefEntries.trailers_dropped q a (req_method q) u b last Ra Rb (HFField.std au) valid chain needed (proj1 (RefEntries.std_definitions au))). exact H.
Qed.
(** The servers take no request out of one that breaks off. *)
Definition cut_post := B "POST / HTTP/1.1" ++ crlf ++ B "Host: a" ++ crlf ++ B "Content-Length: 5" ++ crlf ++ crlf ++ B "ab".
Example servers_refuse : (match server ELost cut_post with Send None r _ Stop => rsp_status r | _ => 0 end) = 400 /\
  (let '(o,r) := relay_next (told_ (told_ relay_open (FromDown cut_post)) (DownEnds ELost)) in (o,r_phase r,down_status (r_out r))) = (Proceed,Finishing,(400,true)).
Proof. split; vm_compute; reflexivity. Qed.

(** The proxy's downstream side, from the end of the connection to [Quit]:
    what it did is what [record_end] asks for. *)
Definition down0 := told_ (told_ relay_open (FromDown cut_post)) (DownEnds ELost).
Definition down1 := does down0.
Definition down2 := told_ down1 (SentDown (length (r_out down1))).
Example proxy_records : Course down0 (([] ++ down_does down0) ++ down_does down1) down2 /\ fst (relay_next down2) = Quit /\
  (([] ++ down_does down0) ++ down_does down1) ++ down_does down2 = [HFH1CoverageTransfer.MarkIncomplete;HFH1CoverageTransfer.Reply 400;HFH1CoverageTransfer.ClosePeer].
Proof.
  split; [|split; vm_compute; reflexivity]. eapply (CR_wrote _ _ _ (r_out down1)); [apply (CR_next _ _ down0), CR_here|vm_compute; reflexivity|apply Nat.le_refl].
Qed.

(** ** Closing
    A CONNECT that says "close" is refused and the server leaves; what is
    already there behind it changes nothing in what is written. Without
    "close" the same octets open the tunnel, and are its first. *)
Definition connect_head := B "CONNECT a:80 HTTP/1.1" ++ crlf ++ B "Host: a:80" ++ crlf.
Definition behind := B "not-http".
Definition put_status (w : bytes) := match client_says RoleUA EOpen (B "CONNECT") w with CRead r z _ => (rsp_status r, says_close (rsp_fields r), z) | _ => (0,false,[]) end.
Example connect_closes : let ask := connect_head ++ B "Connection: close" ++ crlf ++ crlf in
  exists w, desk_decide None (Look EOpen (ask ++ behind) None) = Putting w Leave /\ desk_decide None (Look EOpen ask None) = Putting w Leave /\
    (let '(st,cl,_) := put_status w in (st,cl)) = (403,true) /\ desk_decide None (desk_did (Putting w Leave) (DWrote (length w))) = Over.
Proof. eexists. split; [vm_compute; reflexivity|]. split; [|split]; vm_compute; reflexivity. Qed.
Example connect_opens : exists w, desk_decide None (Look EOpen (connect_head ++ crlf ++ behind) None) = Putting w Echoing /\ put_status w = (200,false,behind).
Proof. eexists. split; [vm_compute; reflexivity|]. vm_compute. reflexivity. Qed.

(** ** Orders that are no lifetime *)
Definition closing_get := mkRequest (B "GET") (B "/") (1,1) [(B "Host",B "a");(s_connection,B "close")] [] [].
Definition said_ok (cl : bool) := mkResponse (1,1) 200 [] ((s_content_length,B "0") :: if cl then [(s_connection,B "close")] else []) [] [].
Import HFH1Lifetime.
(** A request after one that says "close"; a final response to it that
    does not; one that does and no closing. *)
Example no_server_lifetime q : ~ server_lifetime Should [HFH1Lifetime.Start closing_get;HFH1Lifetime.Start q] /\
  ~ server_lifetime Should [HFH1Lifetime.Start closing_get;Complete closing_get (said_ok false);Initiate] /\
  ~ server_lifetime Should [HFH1Lifetime.Start closing_get;Complete closing_get (said_ok true)] /\
  server_lifetime Should [HFH1Lifetime.Start closing_get;Complete closing_get (said_ok true);Initiate].
Proof.
  split; [|split; [|split]].
  - intros [H _]. apply (H [] closing_get [HFH1Lifetime.Start q] eq_refl ltac:(reflexivity) q). now left.
  - intros [_ H]. destruct (H [HFH1Lifetime.Start closing_get] closing_get (said_ok false) [Initiate] eq_refl) as [X _]. discriminate (X ltac:(split; reflexivity) eq_refl).
  - intros [_ H]. destruct (H [HFH1Lifetime.Start closing_get] closing_get (said_ok true) [] eq_refl) as [_ X]. destruct (X ltac:(left; reflexivity)) as [[[]|[]] _].
  - split.
    + intros pre q0 tail E _ q' I. destruct pre as [|a [|b [|c pre]]]; injection E; intros; subst; try discriminate; [|destruct pre; discriminate]. destruct I as [I|[I|[]]]; discriminate.
    + intros pre q0 r tail E. destruct pre as [|a [|b [|c pre]]]; injection E; intros; subst; try discriminate; [|destruct pre; discriminate].
      split; [reflexivity|]. intros _. split; [left; now left|]. intros q' [I|[]]. discriminate.
Qed.
